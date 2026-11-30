-- Prove2me | Theorems.hex_d8.hex_1b.Thm_PositivityTheory_HtPt_Twpair_isFinOpenSub
-- name    : PositivityTheory.HtPt.Twpair.isFinOpenSub
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T10:49:29.616171+00:00
-- url     : https://prove2.me/theorems/d81b1683-2ce8-5bc1-94ef-9bf8236f95b5
-- title:
--   Twpair: is Fin Open Sub
-- statement:
--   The Twpair construction uses the is Fin Open Sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/TwpairGeo.lean#L25-L53
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/TwpairGeo.lean#L25-L53

import Mathlib
import Definitions.hex_f2.hex_16.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpairAlg
import Definitions.hex_5b.hex_91.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FiniteOpenHopfOrder
import Definitions.hex_a4.hex_bc.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsFinOpenSubOfFinite
import Definitions.hex_1b.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsDenominatorRegular
import Definitions.hex_c2.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FinitePartLePreimageOfClosedFibreSubset
import Definitions.hex_b5.hex_26.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwpairGeo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.BT.SubOrder
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Twpair
variable {R : Type} [CommRing R] [IsDomain R] {T : Type} [CommGroup T]

theorem PositivityTheory.HtPt.Twpair.isFinOpenSub [IsLocalRing R] (Γ : QFGroup R T) (U : Γ.G.left.Opens) (hfin : IsFinite (U.ι ≫ Γ.G.hom))
    (hU : ∀ x : Γ.G.left, Γ.G.hom x = IsLocalRing.closedPoint R → x ∈ U) : Γ.IsFinOpenSub U := by sorry
