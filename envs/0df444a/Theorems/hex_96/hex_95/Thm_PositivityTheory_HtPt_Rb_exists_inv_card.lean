-- Prove2me | Theorems.hex_96.hex_95.Thm_PositivityTheory_HtPt_Rb_exists_inv_card
-- name    : PositivityTheory.HtPt.Rb.exists_inv_card
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:41:59.53055+00:00
-- url     : https://prove2.me/theorems/9695df7b-97d3-4beb-91da-e98ded2f52d6
-- title:
--   Rb: exists inv card
-- statement:
--   The Rb construction uses the exists inv card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RbProj.lean#L22-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RbProj.lean#L22-L36

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_d3.hex_15.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbFund
import Definitions.hex_20.hex_f7.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbProj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rb
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
  {F : Type} [Field F] [Fintype F] [DecidableEq F] {N : Type} [AddCommGroup N] [Module F N]

theorem PositivityTheory.HtPt.Rb.exists_inv_card {p f : ℕ} {v : Valuation C NNReal} (hv : v.Integers R)
    (hp : v (p : C) < 1) (hc : Fintype.card F = p ^ f) :
    (Fintype.card Fˣ : C) ≠ 0 ∧ ∃ w : R, algebraMap R C w = (Fintype.card Fˣ : C)⁻¹ := by sorry
