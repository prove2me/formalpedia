-- Prove2me | Theorems.hex_9e.hex_8a.Thm_UpperTheory_eigenspace_factorization_over_nonsplit_places_CMDatum
-- name    : UpperTheory.eigenspace_factorization_over_nonsplit_places_CMDatum
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-19T02:17:49.276724+00:00
-- url     : https://prove2.me/theorems/9e8af751-e5f6-5822-baad-46f8902a7b0c
-- title:
--   Upper Theory: eigenspace factorization over nonsplit places CMDatum
-- statement:
--   The Upper Theory construction uses the eigenspace factorization over nonsplit places CMDatum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/EigenspaceFactorizationOverNonsplitPlacesCMDatum.lean#L188-L282
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/TwistedTraces/EigenspaceFactorizationOverNonsplitPlacesCMDatum.lean#L188-L282

import Mathlib
import Definitions.hex_e9.hex_9a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_TvDefs
import Definitions.hex_74.hex_7a.Def_Development_AutomorphicArithmetic_Foundations_Convolution_IntegrableConvolution_EigBasic
import Definitions.hex_ec.hex_e2.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_CommPrj
import Definitions.hex_c7.hex_2c.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_LocEmb
import Definitions.hex_56.hex_64.Def_Development_AutomorphicArithmetic_Foundations_Convolution_ConvolutionKernels_KernelTransforms_TensEProd
import Definitions.hex_bd.hex_80.Def_Development_AutomorphicArithmetic_Foundations_Convolution_PowerSumTraces_FixLev
import Definitions.hex_3e.hex_c8.Def_Development_AutomorphicArithmetic_TwistedTraces_EigenspaceFactorizationOverNonsplitPlacesCMDatum
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField IsDedekindDomain Filter GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.RightCosetSpace GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Automorphic.CuspidalSpectrum GlobalTheory.IndefiniteRowSideFullHecke.IwahoriDoubleCosets GlobalTheory.PRep Formalism.BasicNotions GlobalTheory.CuspRep GlobalTheory.SmGL PositivityTheory.Rg.Tf.Core PositivityTheory.Rg.Tf.Geo GroundTheory.Global GroundTheory.Global.SemiLocal UpperTheory.ConvolutionTheory UpperTheory.ConvolutionTheory.L1 UpperTheory.ConvolutionTheory.C
open scoped ComplexConjugate Classical InnerProductSpace

theorem UpperTheory.eigenspace_factorization_over_nonsplit_places_CMDatum :
    ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E ≃ₐ[F] E) (n : ℕ) (q : Pl F) (w₀ : PlacesOver E q), GM.Split E q →
        ∀ (μ : Measure (normOneGL E n)) [μ.IsHaarMeasure] (T : Ty σ n q w₀) (L : GM.Loc σ n q w₀)
          (ψ : ∀ v : Pl F, Gw n (T.mk' v).1 → ℂ), FitsV T L ψ → (∀ v ∈ nsS T, ∀ u : PlacesOver E v, u = T.mk' v) →
        ∀ (r : ℕ) (p : Fin r → Pl F), (∀ v, v ∈ nsS T ↔ v ∈ Set.range p) →
          (∀ i, CO (lvN T L (p i))) ∧ (∀ i, ∀ u ∈ lvN T L (p i), ∀ g, ψ (p i) (u * g) = ψ (p i) g) ∧
          offN μ T ⊓ (⨅ i, fixL μ (T.mk' (p i)).1 (lvN T L (p i))) ≤ fixF μ (GM.levE L.UE) := by sorry
