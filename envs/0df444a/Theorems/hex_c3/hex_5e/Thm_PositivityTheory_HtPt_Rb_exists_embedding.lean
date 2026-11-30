-- Prove2me | Theorems.hex_c3.hex_5e.Thm_PositivityTheory_HtPt_Rb_exists_embedding
-- name    : PositivityTheory.HtPt.Rb.exists_embedding
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T23:27:06.562811+00:00
-- url     : https://prove2.me/theorems/c35edeb2-60de-42ae-993d-0748746998a0
-- title:
--   Rb: exists embedding
-- statement:
--   The Rb construction uses the exists embedding property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RbFund.lean#L31-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/RbFund.lean#L31-L61

import Mathlib
import Definitions.hex_70.hex_99.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TeichmullerCharacterOrderGenerates
import Definitions.hex_d3.hex_15.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RbFund
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped Matrix TensorProduct
open Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rb
open GlobalTheory.CompanionTheory.Ar.GR.FundGen Polynomial

theorem PositivityTheory.HtPt.Rb.exists_embedding (p : ℕ) [Fact p.Prime] {C : Type} [Field C] [IsAlgClosed C]
    (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C] (hv : v.Integers R)
    (hp : v (p : C) < 1) (F : Type) [Field F] [Fintype F] [CharP F p] :
    Nonempty (F →+* R ⧸ mIdeal v R hv) := by sorry
