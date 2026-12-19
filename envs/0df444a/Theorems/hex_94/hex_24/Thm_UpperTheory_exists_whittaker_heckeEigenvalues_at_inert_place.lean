-- Prove2me | Theorems.hex_94.hex_24.Thm_UpperTheory_exists_whittaker_heckeEigenvalues_at_inert_place
-- name    : UpperTheory.exists_whittaker_heckeEigenvalues_at_inert_place
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-19T01:20:18.743746+00:00
-- url     : https://prove2.me/theorems/942478b8-f55a-57a6-b645-d2a7a6040ef8
-- title:
--   Upper Theory: exists whittaker hecke Eigenvalues at inert place
-- statement:
--   The Upper Theory construction uses the exists whittaker hecke Eigenvalues at inert place property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ExistsWhittakerHeckeEigenvaluesAtInertPlace.lean#L23-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/WhittakerHecke/ExistsWhittakerHeckeEigenvaluesAtInertPlace.lean#L23-L82

import Definitions.hex_61.hex_0f.Def_Development_AutomorphicArithmetic_Foundations_Convolution_SplitEigenfunctions_CharacterNorms_FacDefs
import Definitions.hex_ad.hex_4b.Def_Development_AutomorphicArithmetic_WhittakerHecke_WhittakerFunctionContinuousBoundedEquivariant
import Definitions.hex_ad.hex_ec.Def_Development_AutomorphicArithmetic_WhittakerHecke_PowerSeriesCompleteHomogeneousTwoMulEqOne
import Definitions.hex_66.hex_26.Def_Development_AutomorphicArithmetic_WhittakerHecke_EigAtCmDatumOperatorOfEigAt
import Definitions.hex_32.hex_a4.Def_Development_AutomorphicArithmetic_WhittakerHecke_EigenformShintaniFormulaAtPlace
import Definitions.hex_f2.hex_6f.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsGoodCharacterOfInertCMDatum
import Definitions.hex_03.hex_c4.Def_Development_AutomorphicArithmetic_Foundations_Convolution_RealGroupAnalysis_UnramifiedSplitting_LcLaws
import Definitions.hex_65.hex_00.Def_Development_AutomorphicArithmetic_WhittakerHecke_ExistsWhittakerHeckeEigenvaluesAtInertPlace
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix Topology Filter
open Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.Published GroundTheory.Global GroundTheory.Automorphic.GJMatrix
open UpperTheory.ConvolutionTheory.R2 UpperTheory.ConvolutionTheory.RankTwoDescent
open scoped Classical
open UpperTheory.ConvolutionTheory.R2.G (FS2 Rw nE row)
open UpperTheory.V.Af.Smo (EigAt)
open scoped ComplexOrder

theorem UpperTheory.exists_whittaker_heckeEigenvalues_at_inert_place :
    ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (D : Dat ℚ E) (P : CuspSub E 2) (ω χ : HChar ℚ),
          CenN P ω → (∀ a, (χ.1 a * ω.1 a) ^ 2 = 1) → ∀ (L N : ℕ) φ, admitted D ω φ → Gd D P L N φ → ∀ a, IsAs P χ N a → ∀ v : H.P ℚ, ¬ Bad N v → ∀ w : H.P E, w.under (𝓞 ℚ) = v → H.Inert D v w →
          ∃ m : ℕ → ℂ, m 0 = 1 ∧
            (∀ (k : ℕ) g, (∀ w : H.P E, w.under (𝓞 ℚ) = v → H.KAt w g) → Wo D φ (em E (aE (pv v ^ k)) * g) = m k * Wo D φ g) ∧
            ((∃ h, Wo D φ h ≠ 0) → (PowerSeries.mk fun k => a (normV v ^ k)) * (1 - PowerSeries.X ^ 2) =
              PowerSeries.mk fun k => ((normV v ^ k : ℕ) : ℂ) * ((χ.val v : ℂˣ) : ℂ) ^ k * m k) := by sorry
