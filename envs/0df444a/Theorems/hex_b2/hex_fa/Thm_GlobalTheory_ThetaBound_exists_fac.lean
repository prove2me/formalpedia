-- Prove2me | Theorems.hex_b2.hex_fa.Thm_GlobalTheory_ThetaBound_exists_fac
-- name    : GlobalTheory.ThetaBound.exists_fac
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:37:08.303823+00:00
-- url     : https://prove2.me/theorems/b2fafca8-a78f-5fd6-85c9-e91a46cf246c
-- title:
--   Theta Bound: exists fac
-- statement:
--   The Theta Bound construction uses the exists fac property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ThetaGeneratorPlaceValuationBound.lean#L70-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ThetaGeneratorPlaceValuationBound.lean#L70-L86

import Mathlib
import Definitions.hex_dd.hex_a6.Def_Development_AbelianVarietyTheory_Statements_ShortVectorBound_ScaledLatticesInSupLattices
import Definitions.hex_de.hex_31.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValuationLowerBoundHostFieldAllPlacesStatement
import Definitions.hex_5c.hex_27.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsExtAllModelsUniformised
import Definitions.hex_81.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_HarmonicValueTranslatedProductValuationBoundStatement
import Definitions.hex_6c.hex_81.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SumSupportCMul
import Definitions.hex_0f.hex_93.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ExistsThetaValData
import Definitions.hex_f9.hex_ed.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_DvdOfCastDvd
import Definitions.hex_d8.hex_39.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricTranslatesMultiplicationPullbackDescrip
import Definitions.hex_3c.hex_48.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ThetaRuleValueIntegralFramedPointExtensionFieldStatement
import Definitions.hex_ab.hex_99.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_EmbEqOfInPsi
import Definitions.hex_3a.hex_f1.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_HalfPrincipalAndSplit
import Definitions.hex_63.hex_46.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_StarRingExtOfStar
import Definitions.hex_73.hex_46.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_FFVMap
import Definitions.hex_d9.hex_35.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_SumSingleEmbeddingExtendLe
import Definitions.hex_6d.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_ThetaGeneratorPlaceValuationBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie IsDedekindDomain
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory GlobalTheory.ThetaBound
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : Host E} {Dw : Datum H} {l : Level H}

theorem GlobalTheory.ThetaBound.exists_fac (Xo : Moduli Dw l) (π : 𝓞 E) (hM : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ l.M → ¬ ℓ ^ 2 ∣ l.M ∧
      ∃ α α' : 𝓞 E, α * α' = π ∧ α * H.bar α = (ℓ : 𝓞 E) ∧ l.Mb ≤ Ideal.span {H.bar α}) (ℓ : ℕ) (hp : ℓ.Prime) :
    ∃ (n' A Bn : ℕ) (α α' β : 𝓞 E), α * α' = π ∧ Nat.Coprime n' ℓ ∧ (l.M : 𝓞 E) = β * α * n' ∧
      α * H.bar α = (A : 𝓞 E) ∧ β * H.bar β = (Bn : 𝓞 E) ∧
      ∀ (T : Over Xo.X) (t : T ⟶ Xo.univ.t.G), KilledBy Xo (l.Mb ^ 2) t →
        t ^ (l.M ^ 2) = 1 ∧ (t ≫ Xo.univ.t.act.act β) ^ (n' ^ 2 * A) = 1 := by sorry
