-- Prove2me | Theorems.hex_52.hex_db.Thm_PositivityTheory_HtPt_Gi_fin_compare
-- name    : PositivityTheory.HtPt.Gi.fin_compare
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:00:38.812843+00:00
-- url     : https://prove2.me/theorems/52dbf902-aec1-5511-8ac9-70d8cf8ebd0c
-- title:
--   Gi: fin compare
-- statement:
--   The Gi construction uses the fin compare property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsIncl.lean#L65-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/ExistsIncl.lean#L65-L122

import Definitions.hex_96.hex_ac.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GiResGeo
import Definitions.hex_15.hex_42.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GiResAlg
import Definitions.hex_56.hex_3b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_Twpdiv
import Definitions.hex_b8.hex_a4.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_ExistsIncl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct NumberField GlobalTheory GlobalTheory.PDivGroup GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.BT GlobalTheory.CompanionTheory.Ar.HT ReciprocityTheory.ChartRestriction.G.Semi
open GlobalTheory.CompanionTheory.Ar.BT.SubOrder PositivityTheory.HtPt.Twhopf
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gi

theorem PositivityTheory.HtPt.Gi.fin_compare {R : Type} [CommRing R] [IsDomain R] [IsIntegrallyClosed R] [IsLocalRing R]
    (hR : ∀ P : Ideal R, P.IsPrime → P = ⊥ ∨ P = IsLocalRing.maximalIdeal R) {T T' : Type} [CommGroup T]
    [CommGroup T'] [Finite T] [Finite T'] {Γ : QFGroup R T} {Γ' : QFGroup R T'} {N : ℕ} (j : Γ.G ⟶ Γ'.G)
    (hinj : ∀ (Y) (y y' : Y ⟶ Γ.G), y ≫ j = y' ≫ j → y = y') (hker : ∀ (Y) (z : Y ⟶ Γ'.G), z ^ N = 1 ↔ ∃ y, y ≫ j = z)
    (κ : T →* T') (hk : ∀ t, Γ.pt t ≫ j = Γ'.pt (κ t)) {U : Γ.G.left.Opens} {U' : Γ'.G.left.Opens}
    (hF : Γ.IsFinOpenSub U) (hF' : Γ'.IsFinOpenSub U')
    (hU : ∀ g : Γ.G.left, Γ.G.hom g = IsLocalRing.closedPoint R → g ∈ U)
    (hU' : ∀ g : Γ'.G.left, Γ'.G.hom g = IsLocalRing.closedPoint R → g ∈ U') {H : Subgroup T} {H' : Subgroup T'}
    (hH : ∀ t, t ∈ H ↔ ∀ z, (Γ.pt t).left z ∈ U) (hH' : ∀ t, t ∈ H' ↔ ∀ z, (Γ'.pt t).left z ∈ U')
    (hB' : IsHopfOrder (Γ'.btOrder ⊤)) :
    (∀ f ∈ Γ'.btOrder ⊤, ∃ g ∈ Γ.btOrder ⊤, ∀ h ∈ H, g h = f (κ h)) ∧
    (∀ g ∈ Γ.btOrder ⊤, ∃ f ∈ Γ'.btOrder ⊤, ∀ h ∈ H, g h = f (κ h)) ∧
    ∀ f ∈ Γ'.btOrder ⊤, (∀ t, f (κ t) = 0) → ∃ g ∈ torsJ (Γ'.btOrder ⊤) N, ∀ h ∈ H', g.1 h = f h := by sorry
