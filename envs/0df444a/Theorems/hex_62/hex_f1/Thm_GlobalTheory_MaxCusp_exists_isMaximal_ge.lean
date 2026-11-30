-- Prove2me | Theorems.hex_62.hex_f1.Thm_GlobalTheory_MaxCusp_exists_isMaximal_ge
-- name    : GlobalTheory.MaxCusp.exists_isMaximal_ge
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:55:44.590252+00:00
-- url     : https://prove2.me/theorems/62f143f3-3207-59ca-bb37-aef8e0b5dff1
-- title:
--   Max Cusp: exists is Maximal ge
-- statement:
--   The Max Cusp construction uses the exists is Maximal ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsMaximalMemSpan.lean#L64-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ThetaShiftProofs/ExistsIsMaximalMemSpan.lean#L64-L82

import Mathlib
import Definitions.hex_04.hex_90.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsLZBasis
import Definitions.hex_e8.hex_03.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_HyperbolicFlagDataBasePoint
import Definitions.hex_b0.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_IntegerRingSmulMemSubmodule
import Definitions.hex_d2.hex_72.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsMaximalMemSpan
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.MaxCusp
open NumberField Complex MeasureTheory Module ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.TorusFourier
open scoped ComplexConjugate
noncomputable section
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r d : ℕ}

theorem GlobalTheory.MaxCusp.exists_isMaximal_ge (X : Data E r) {V : Submodule E (Fin r → E)}
    (hV : IsIsotropicSub X.Gm V) :
    ∃ (d : ℕ) (u : Fin d → Fin r → E), IsMaximal X u ∧ V ≤ Submodule.span E (Set.range u) := by sorry
