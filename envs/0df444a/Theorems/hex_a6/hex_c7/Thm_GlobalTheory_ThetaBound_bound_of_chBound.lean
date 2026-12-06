-- Prove2me | Theorems.hex_a6.hex_c7.Thm_GlobalTheory_ThetaBound_bound_of_chBound
-- name    : GlobalTheory.ThetaBound.bound_of_chBound
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:18:26.36751+00:00
-- url     : https://prove2.me/theorems/a6c7ae92-dbf1-55b1-9873-9a01b03f5fa1
-- title:
--   Theta Bound: bound of ch Bound
-- statement:
--   The Theta Bound construction uses the bound of ch Bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ThetaGeneratorPlaceValuationBound.lean#L88-L148
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/ThetaGeneratorPlaceValuationBound.lean#L88-L148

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

theorem GlobalTheory.ThetaBound.bound_of_chBound (Xo : Moduli Dw l) (c : Coeff l) (π : 𝓞 E) (hπ : π ≠ 0)
    (hM : ∀ ℓ : ℕ, ℓ.Prime → ℓ ∣ l.M → ¬ ℓ ^ 2 ∣ l.M ∧
      ∃ α α' : 𝓞 E, α * α' = π ∧ α * H.bar α = (ℓ : 𝓞 E) ∧ l.Mb ≤ Ideal.span {H.bar α})
    [inst : StarRing (𝓞 E)] (nab : NabV Xo c) (hnab : IsNab Xo c nab) (la : HeightOneSpectrum (𝓞 c.F))
    (w : (E →+* ℂ) × ℕ → ℕ) (n : ℕ) (ρ : ℝ)
    (hρ : ∀ (T : CDVR) (io : c.F →+* T.Fr) (y : IntFr Xo c T io) (C : IntegralChartA3 Xo c T io y) (e : ℕ),
      OverLa la T.V io e → ChBound C e ρ w n)
    (T : CDVR) (io : c.F →+* T.Fr) (e : ℕ) (ho : OverLa la T.V io e) (y : IntFr Xo c T io) (hy : T.FinRes)
    (f : Rul Xo c) (hf : f ∈ thGen Xo c nab w n) :
    ((-(ρ + ((vLa la (nrm Dw c w π) : ℤ) : ℝ)) : ℝ) : EReal) ≤ nval T.V e (evI y f) := by sorry
