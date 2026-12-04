-- Prove2me | Theorems.hex_9d.hex_1a.Thm_GlobalTheory_SquareAgree_kapX_surjective
-- name    : GlobalTheory.SquareAgree.kapX_surjective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T13:47:38.442841+00:00
-- url     : https://prove2.me/theorems/9d1abbec-3fda-5a0f-b901-710699aa928b
-- title:
--   Square Agree: kap X surjective
-- statement:
--   The Square Agree construction uses the kap X surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryToTransposeGramGroupMapSurjective.lean#L12-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryToTransposeGramGroupMapSurjective.lean#L12-L42

import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_4f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryToTransposeGramGroupMapSurjective
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Matrix Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SquareAgree
set_option maxHeartbeats 1000000

theorem GlobalTheory.SquareAgree.kapX_surjective : ∀ (D : D7) (X : HSp D) {d : ℕ} (e : Fin X.rank ≃ Fin d) {J : Matrix (Fin d) (Fin d) D.host.E}
    (hJ : J = D.host.xi0 • Matrix.reindex e e X.gramᵀ), Function.Surjective (GlobalTheory.SquareAgree.kapX X e hJ) := by sorry
