-- Prove2me | Theorems.hex_87.hex_f6.Thm_GlobalTheory_T_unitaryToTransposeGramGroupMap_surjective
-- name    : GlobalTheory.T.unitaryToTransposeGramGroupMap_surjective
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T13:55:41.31194+00:00
-- url     : https://prove2.me/theorems/87f68d9c-90c4-5a5e-a874-4b93130019fd
-- title:
--   T: unitary To Transpose Gram Group Map surjective
-- statement:
--   The T construction uses the unitary To Transpose Gram Group Map surjective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryToTransposeGramGroupMapSurjectiveStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/UnitaryToTransposeGramGroupMapSurjectiveStatement.lean#L8-L9

import Mathlib
import Definitions.hex_4f.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryToTransposeGramGroupMapSurjective
import Mathlib
import Definitions.hex_30.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ThetaEqB
import Definitions.hex_ae.hex_14.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnitaryToTransposeGramGroupMapSurjectiveStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Matrix Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.unitaryToTransposeGramGroupMap_surjective : ∀ (D : D7) (X : HSp D) {d : ℕ} (e : Fin X.rank ≃ Fin d) {J : Matrix (Fin d) (Fin d) D.host.E} (hJ : J = D.host.xi0 • Matrix.reindex e e X.gramᵀ), Function.Surjective (GlobalTheory.SquareAgree.kapX X e hJ) := by sorry
