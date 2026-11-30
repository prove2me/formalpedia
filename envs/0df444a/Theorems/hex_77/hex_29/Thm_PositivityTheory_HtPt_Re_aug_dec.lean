-- Prove2me | Theorems.hex_77.hex_29.Thm_PositivityTheory_HtPt_Re_aug_dec
-- name    : PositivityTheory.HtPt.Re.aug_dec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T23:35:08.061142+00:00
-- url     : https://prove2.me/theorems/7729d86e-9905-59cc-b5eb-baaa75233d5d
-- title:
--   Re: aug dec
-- statement:
--   The Re construction uses the aug dec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ReBase.lean#L203-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ReBase.lean#L203-L225

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_57.hex_6a.Def_ReciprocityTheory_DualLattices_MemDualLat
import Definitions.hex_e0.hex_c0.Def_ReciprocityTheory_DualLattices_IsUnitDetOfSpanEq
import Definitions.hex_0f.hex_b9.Def_ReciprocityTheory_DualLattices_PowMemCarrier
import Definitions.hex_72.hex_d9.Def_ReciprocityTheory_DualLattices_HasLenCokerDet
import Definitions.hex_2c.hex_20.Def_ReciprocityTheory_DualLattices_MemOfSumSingleEqZero
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_c4.hex_b2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ReBase
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ReciprocityTheory.PGsh.L2 ReciprocityTheory.PGsh.Up GlobalTheory.CompanionTheory.Ar.GR
open scoped Matrix
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Re
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]

theorem PositivityTheory.HtPt.Re.aug_dec {N : Type} [AddCommGroup N] [Fintype N] [DecidableEq N]
    (AA : HopfOrder (C := C) R N) (a b : N →+ N)
    (ha : ∀ g ∈ AA.carrier, (fun x => g (a x)) ∈ AA.carrier)
    (hb : ∀ g ∈ AA.carrier, (fun x => g (b x)) ∈ AA.carrier) {g : N → C}
    (hg : g ∈ augIdeal AA.carrier) :
    (fun x => g (a x + b x) - g (a x) - g (b x)) ∈ sqIdeal (augIdeal AA.carrier) := by sorry
