-- Prove2me | Theorems.hex_72.hex_4b.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_HodgeA_propA_of_hodgeTower
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.HodgeA.propA_of_hodgeTower
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T09:55:31.964529+00:00
-- url     : https://prove2.me/theorems/724b664f-587d-5aa4-8ba0-c7bf37141341
-- title:
--   Hodge A: prop A of hodge Tower
-- statement:
--   The Hodge A construction uses the prop A of hodge Tower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/HodgeTieGalois.lean#L38-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/DivisibilityProofs/HodgeTieGalois.lean#L38-L63

import Mathlib
import Definitions.hex_04.hex_2e.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpPair
import Definitions.hex_84.hex_e1.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_CmpSt
import Definitions.hex_bd.hex_8f.Def_Development_AutomorphicSpectrum_Statements_GeometryStatements_PadicIntegersHenselianFiniteResidue
import Definitions.hex_d7.hex_62.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_Proportional
import Definitions.hex_f7.hex_88.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_TowerSymmetryLimitCompatStatement
import Definitions.hex_60.hex_5a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_CmTypeHostAutPermutationStatement
import Definitions.hex_90.hex_58.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ExistsUniqueHostAutEmbeddingStatement
import Definitions.hex_42.hex_56.Def_Development_AutomorphicSpectrum_Proofs_DivisibilityProofs_HodgeTieGalois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial AlgebraicGeometry CategoryTheory NumberField Filter Topology ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (IsPullHerm imageZ blockFnField)
open GlobalTheory.CompanionTheory.Ar.Cmp.HodgeA

theorem GlobalTheory.CompanionTheory.Ar.Cmp.HodgeA.propA_of_hodgeTower : CmpPair → TwistAut → ∀ (II : IntersectionSystem), IsFullIntersectionSystem II → ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (D : Datum H) (l : Level H) (Xo : Moduli D l) (c : Coeff l) (O : Type) [CommRing O] (β : O →+* c.F) (Y : Model Xo c β) [DecidableEq (CMType H)] (T : Top.RootTower (CMType H) (D.p + D.q)) (S : ℕ → Finset ℕ) (n : ℕ) (tie : ∀ B k, HodgeTie Y (S B) n (T.M B k)), IsGalois ℚ E → Mono (spMap β) → T.Conv II → (∀ B k k', ∀ p ∈ S B, (tie B k').A.R p = (tie B k).A.R p) → (∀ (B : ℕ) (Φ : Xo.X ≅ Xo.X), Φ.hom ≫ Xo.s = Xo.s → ∃ π : Equiv.Perm T.Comp, ∀ k, IsImageCpt Φ (tie B k).A (tie B (π k)).A) → T.PropA II := by sorry
