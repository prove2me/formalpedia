-- Prove2me | Theorems.hex_c2.hex_1e.Thm_PositivityTheory_HtPt_Gi_core
-- name    : PositivityTheory.HtPt.Gi.core
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T14:04:21.66615+00:00
-- url     : https://prove2.me/theorems/c21e3f07-07ae-5cf5-96e2-c944a8aa76ef
-- title:
--   Gi: core
-- statement:
--   The Gi construction uses the core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GiResGeo.lean#L90-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GiResGeo.lean#L90-L179

import Definitions.hex_41.hex_aa.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TwhopfMain
import Definitions.hex_96.hex_ac.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GiResGeo
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj GlobalTheory.CompanionTheory.Ar.BT
  GlobalTheory.CompanionTheory.Ar.BT.SubOrder PositivityTheory.HtPt.Twhopf
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gi
variable {R : Type} [CommRing R] [IsLocalRing R] {W W' : Over (Spec (CommRingCat.of R))} [GrpObj W']
set_option maxHeartbeats 400000

theorem PositivityTheory.HtPt.Gi.core {N : ℕ} (j : W ⟶ W') (hinj : ∀ (Y) (y y' : Y ⟶ W), y ≫ j = y' ≫ j → y = y')
    (hker : ∀ (Y) (z : Y ⟶ W'), z ^ N = 1 ↔ ∃ y, y ≫ j = z) (U : W.left.Opens) (U' : W'.left.Opens)
    (hF : IsFinite (U.ι ≫ W.hom)) (hF' : IsFinite (U'.ι ≫ W'.hom))
    (hU : ∀ x : W.left, W.hom x = IsLocalRing.closedPoint R → x ∈ U)
    (hU' : ∀ x : W'.left, W'.hom x = IsLocalRing.closedPoint R → x ∈ U') :
    ∃ r : Γ(W'.left, U') →+* Γ(W.left, U), Function.Surjective r ∧
      (∀ (z : genPt R ⟶ W) h, ∃ h', ∀ s, valAt z.left U h (r s) = valAt (z ≫ j).left U' h' s) ∧
      ∀ I : Ideal Γ(W'.left, U'), (∀ s c, (∀ (z : genPt R ⟶ W') h, ∃ hN h1, valAt z.left U' h c =
        valAt (z ^ N).left U' hN s - valAt (1 : genPt R ⟶ W').left U' h1 s) → c ∈ I) → RingHom.ker r ≤ I := by sorry
