-- Prove2me | Theorems.hex_c9.hex_70.Thm_PositivityTheory_HtPt_Ri_tight_of
-- name    : PositivityTheory.HtPt.Ri.tight_of
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T04:32:04.391203+00:00
-- url     : https://prove2.me/theorems/c970b0d6-25f3-4002-9878-b1ec85670b7a
-- title:
--   Ri: tight of
-- statement:
--   The Ri construction uses the tight of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HasLenOfSurj.lean#L55-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/HasLenOfSurj.lean#L55-L227

import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_a2.hex_9b.Def_ReciprocityTheory_DualLattices_CharTableIsUnit
import Definitions.hex_72.hex_27.Def_ReciprocityTheory_DualLattices_SqIdeal
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_15.hex_d1.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_RiEasy
import Definitions.hex_25.hex_b1.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_HasLenOfSurj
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
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Ri

theorem PositivityTheory.HtPt.Ri.tight_of (p : ℕ) [hp : Fact p.Prime] (C : Type) [Field C] [IsAlgClosed C] [CharZero C]
    (v : Valuation C NNReal) (R : Type) [CommRing R] [Algebra R C] (hv : v.Integers R)
    (hpv : v (p : C) < 1) (AA : HopfOrder (C := C) R (ZMod p))
    (hg : ∃ g ∈ AA.carrier, g 0 = 0 ∧ g 1 = p) :
    IsTight v p AA.carrier ∧ ∀ K, GenAF p AA.carrier K := by sorry
