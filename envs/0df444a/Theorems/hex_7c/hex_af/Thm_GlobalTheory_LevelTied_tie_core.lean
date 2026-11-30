-- Prove2me | Theorems.hex_7c.hex_af.Thm_GlobalTheory_LevelTied_tie_core
-- name    : GlobalTheory.LevelTied.tie_core
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T00:30:31.393999+00:00
-- url     : https://prove2.me/theorems/7cafd9b0-9c1e-552d-b511-e032c03f2d8f
-- title:
--   Level Tied: tie core
-- statement:
--   The Level Tied construction uses the tie core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsClassicalLevelDataCoverSelfDual.lean#L222-L323
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SiegelThetaTransformation/ExistsClassicalLevelDataCoverSelfDual.lean#L222-L323

import Mathlib
import Definitions.hex_04.hex_70.Def_Development_AbelianVarietyTheory_Definitions_SpanningFamilies_IsBaseClassLevelAdapted
import Definitions.hex_5a.hex_48.Def_Formalism_LocalToGlobal_ProjectiveLattices_CuspFree
import Definitions.hex_05.hex_5e.Def_Formalism_SharpRestriction_Divisibility_GeneratorPowers_ThExprUniqOfChartIndep2
import Definitions.hex_73.hex_b3.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_AnChartAsm
import Definitions.hex_7e.hex_13.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_CmHostUnitAddConjEqOne
import Definitions.hex_59.hex_50.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_HalvesFreeAndAdjoint
import Definitions.hex_78.hex_1d.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_GeneralLinearGroupCharEqOneOfDetEqOne
import Definitions.hex_a5.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_LevelStructureProperties
import Definitions.hex_79.hex_42.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ExistsClassicalLevelDataCoverSelfDual
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField Matrix Complex
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.FD GlobalTheory GlobalTheory.ThFr
open ReciprocityTheory.ChartRestriction.G.Geo.Tor hiding Level
open GlobalTheory.SW hiding Level
open Formalism.L2.Pj Formalism.L2.PjFree
open scoped ComplexConjugate Classical
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.Dict
open GlobalTheory GlobalTheory.LevelTied
open GlobalTheory.SW.Lev GlobalTheory.HalfPairing
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ} {X : Data E r}
variable {La : Type} [AddCommGroup La] [Module (𝓞 E) La]

theorem GlobalTheory.LevelTied.tie_core (D : SW.Level X) {𝔐 J : Ideal (𝓞 E)} (hprod : D.𝔪 = 𝔐 * J) (hcop : IsCoprime 𝔐 J)
    (hgrp : ∀ k : GL (Fin r) (𝓞 E ⧸ D.𝔪), (∀ i j, ∃ a ∈ 𝔐,
      (k : Matrix (Fin r) (Fin r) (𝓞 E ⧸ D.𝔪)) i j - (1 : Matrix (Fin r) (Fin r) (𝓞 E ⧸ D.𝔪)) i j =
        Ideal.Quotient.mk D.𝔪 a) → k ∈ D.J)
    (e : (La ⧸ (J • ⊤ : Submodule (𝓞 E) La)) ≃ₗ[𝓞 E] (Fin r → 𝓞 E ⧸ J))
    (f : (Fin r → La ⧸ (J • ⊤ : Submodule (𝓞 E) La)) → ℂ)
    (hf0 : ∀ x, f x ≠ 0 → Submodule.span (𝓞 E) (Set.range x) = ⊤)
    (hf1 : ∀ z, Submodule.span (𝓞 E) (Set.range z) = ⊤ → ‖f z‖ = 1)
    (hf2 : ∀ z, Submodule.span (𝓞 E) (Set.range z) = ⊤ → ∀ (k : D.J) (a : Matrix (Fin r) (Fin r) (𝓞 E)),
      a.map (Ideal.Quotient.mk D.𝔪) = (k : GL (Fin r) (𝓞 E ⧸ D.𝔪)) →
        f (fun i => ∑ j, a j i • z j) = f z * (D.lam k : ℂˣ))
    {L : Lt E r} (hLl : L ∈ D.lats) (δ : La →ₗ[𝓞 E] (Fin r → E)) (hδ : ∀ a, δ a ∈ L)
    (hL : L ≤ LinearMap.range δ ⊔ J • L) {n : ℕ} (hn : r ≤ n) :
    ∃ t : ℂ, ‖t‖ = 1 ∧ ∀ (xs : Fin r → La) (y : Matrix (Fin n) (Fin r) E),
      (∀ i : Fin r, Cong X J (y (Fin.castLE hn i)) (δ (xs i)) ∧ Cong X 𝔐 (y (Fin.castLE hn i)) (D.β i)) →
      (∀ k : Fin n, r ≤ (k : ℕ) → Cong X 𝔐 (y k) 0) →
      f (fun b => Submodule.Quotient.mk (xs b)) = t * datF D 𝔐 hn y := by sorry
