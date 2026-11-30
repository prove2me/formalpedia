-- Prove2me | Theorems.hex_b5.hex_b7.Thm_GlobalTheory_CompanionTheory_Ar_WeilObj_obj_tate_at
-- name    : GlobalTheory.CompanionTheory.Ar.WeilObj.obj_tate_at
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T10:01:27.303413+00:00
-- url     : https://prove2.me/theorems/b5b77113-aee7-505a-8e4d-7523954e524d
-- title:
--   Weil Obj: obj tate at
-- statement:
--   The Weil Obj construction uses the obj tate at property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsGenericWeilPairing.lean#L122-L162
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ExistsGenericWeilPairing.lean#L122-L162

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_a5.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GenWeil
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_03.hex_1c.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IsHTFormOver
import Definitions.hex_12.hex_c1.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_WeilIsGrpPullbackOfCommute
import Definitions.hex_58.hex_f8.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FirstCohomology_ThetaMove
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_c1.hex_37.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_WeilPairingBaseChangeUnitStatement
import Definitions.hex_22.hex_e0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsGenericWeilPairing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.WeilObj

theorem GlobalTheory.CompanionTheory.Ar.WeilObj.obj_tate_at : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H)
    (B : Type) [CommRing B] (b : Base l B) (S X : Scheme.{0}) (s : S ⟶ Sp B) (o : Obj D l b s) (t : SAB H X)
    (f : S ⟶ X) (_ : SABMap o.t t f) (Ω : Type) [Field Ω] (ξ₀ : Sp Ω ⟶ S) (k : Type) [Field k] [IsAlgClosed k]
    (i : Ω →+* k) (n : ℕ), 0 < n → ∃ (ζk : kˣ) (ev : D.La → (Over.mk (spMap i ≫ ξ₀ ≫ f) ⟶ t.G)),
      IsPrimitiveRoot ζk n ∧ (∀ a c, ev (a + c) = ev a * ev c) ∧ (∀ a, ev a = 1 ↔ ∃ c, a = n • c) ∧
      (∀ x, x ^ n = 1 ↔ ∃ a, ev a = x) ∧
      ∀ a c, Out.WeilIs t.G t.PP.L n (ev a) (ev c) (unitOn (ζk ^ D.EF a c)) := by sorry
