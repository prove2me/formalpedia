-- Prove2me | Theorems.hex_c7.hex_8e.Thm_PositivityTheory_HtPt_Rh_pull_eq
-- name    : PositivityTheory.HtPt.Rh.pull_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T23:28:07.232334+00:00
-- url     : https://prove2.me/theorems/c78e1977-0a04-4931-b916-96208bfa014f
-- title:
--   Rh: pull eq
-- statement:
--   The Rh construction uses the pull eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/TensorSpanLe.lean#L87-L175
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/TensorSpanLe.lean#L87-L175

import Mathlib
import Definitions.hex_0f.hex_4a.Def_ReciprocityTheory_DualLattices_CotangentSurjective
import Definitions.hex_fe.hex_60.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_IsTight
import Definitions.hex_76.hex_c6.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_StepOrderRes
import Definitions.hex_57.hex_6a.Def_ReciprocityTheory_DualLattices_MemDualLat
import Definitions.hex_5a.hex_4a.Def_ReciprocityTheory_DualLattices_MemSupOfRestrictToSubgroupMemSq
import Definitions.hex_59.hex_f9.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_EqOfProdEq
import Definitions.hex_1b.hex_2d.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TensorSpanLe
import Theorems.hex_b5.hex_f6.Thm_ReciprocityTheory_PGsh_L2_h2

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
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Rh
open scoped TensorProduct Kronecker
variable {C : Type} [Field C] {R : Type} [CommRing R] [Algebra R C]
  {Q : Type} [AddCommGroup Q] [Fintype Q] [DecidableEq Q]

theorem PositivityTheory.HtPt.Rh.pull_eq (hinj : Function.Injective (algebraMap R C)) (A : HopfOrder (C := C) R Q)
    {N' : Type} [AddCommGroup N'] [Fintype N'] [DecidableEq N'] (A' : HopfOrder (C := C) R N')
    (i : Q →+ N') (h1 : ∀ g ∈ A'.carrier, (fun x => g (i x)) ∈ A.carrier)
    (h2 : ∀ g ∈ A.carrier, g 0 = 0 →
      g ∈ (augIdeal A'.carrier).map (LinearMap.funLeft R C (i : Q → N')) * A.carrier) :
    A.carrier ≤ A'.carrier.map (LinearMap.funLeft R C (i : Q → N')) := by sorry
