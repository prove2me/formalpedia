-- Prove2me | Theorems.hex_6c.hex_db.Thm_GlobalTheory_GenericFibreChart_exists_isPullback_generic
-- name    : GlobalTheory.GenericFibreChart.exists_isPullback_generic
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T19:24:59.226987+00:00
-- url     : https://prove2.me/theorems/6cdba3cf-5800-54c0-9b41-b84685dc9fac
-- title:
--   Generic Fibre Chart: exists is Pullback generic
-- statement:
--   The Generic Fibre Chart construction uses the exists is Pullback generic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPullbackGeneric.lean#L43-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsIsPullbackGeneric.lean#L43-L81

import Mathlib
import Definitions.hex_94.hex_66.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SubsetSpanBy
import Definitions.hex_83.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsIsPullbackGeneric
import Theorems.hex_69.hex_c1.Thm_GlobalTheory_VB_IsVB_pullback

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.ZM GlobalTheory.SiegelTor GlobalTheory.TorRef
open scoped CategoryTheory.Obj
open GlobalTheory.Desc
open GlobalTheory GlobalTheory.GenericFibreChart

theorem GlobalTheory.GenericFibreChart.exists_isPullback_generic :
    ∀ (R₀ : Type) [CommRing R₀] (f : R₀) (A : Over (Sp (Localization.Away f))) (R : Type)
      [CommRing R] [IsDomain R] (ρ : R₀ →+* R), ρ f ≠ 0 →
      ∀ (G : Over (Sp R)) (V : G.left.Opens) (φ : V.toScheme ⟶ A.left),
      (∀ z : G.left, z ∈ V ↔ ρ f ∉ (G.hom z).asIdeal) →
      IsPullback φ (V.ι ≫ G.hom) (A.hom ≫ GlobalTheory.Desc.awayMap f) (spMap ρ) →
      ∃ (g : Sp (FractionRing R) ⟶ Sp (Localization.Away f))
        (l : pullback G.hom (jK R) ⟶ V.toScheme),
        l ≫ V.ι = pullback.fst G.hom (jK R) ∧
          IsPullback (l ≫ φ) (pullback.snd G.hom (jK R)) A.hom g := by sorry
