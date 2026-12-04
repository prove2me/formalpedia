-- Prove2me | Theorems.hex_d8.hex_aa.Thm_GlobalTheory_JetCharScale_scaleVar_hom
-- name    : GlobalTheory.JetCharScale.scaleVar_hom
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T03:10:57.357991+00:00
-- url     : https://prove2.me/theorems/d8aaf3af-7d47-51bf-bb79-d45afab74925
-- title:
--   Jet Char Scale: scale Var hom
-- statement:
--   The Jet Char Scale construction uses the scale Var hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetOperatorCharacterScaledTable.lean#L73-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JetOperatorCharacterScaledTable.lean#L73-L89

import Mathlib
import Definitions.hex_46.hex_98.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_SubDSharpInDeg
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_3e.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JetOperatorCharacterScaledTable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.JetCharScale
variable {K : Type} [Field K]
variable {ι : Type} {a b : ℕ}
variable [Fintype ι]

theorem GlobalTheory.JetCharScale.scaleVar_hom [DecidableEq ι] (w : ι → K) (d : ι → ℕ) {Q : Pol K ι b}
    (hQ : ∀ τ, IsWeightedHomogeneous (GlobalTheory.JetDeg.posW b τ) Q (d τ)) :
    scaleVar (fun v => w v.1) Q = (∏ τ, w τ ^ d τ) • Q := by sorry
