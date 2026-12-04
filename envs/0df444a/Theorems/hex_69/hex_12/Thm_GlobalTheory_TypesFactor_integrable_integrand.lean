-- Prove2me | Theorems.hex_69.hex_12.Thm_GlobalTheory_TypesFactor_integrable_integrand
-- name    : GlobalTheory.TypesFactor.integrable_integrand
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T17:36:18.091065+00:00
-- url     : https://prove2.me/theorems/69127956-897d-5ca2-a5d1-50fe3759b60f
-- title:
--   Types Factor: integrable integrand
-- statement:
--   The Types Factor construction uses the integrable integrand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RegularSemisimpleTestVanishing.lean#L96-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/RegularSemisimpleTestVanishing.lean#L96-L116

import Mathlib
import Definitions.hex_61.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasTypeVec
import Definitions.hex_de.hex_56.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_LabesseWaldspurger
import Definitions.hex_16.hex_94.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_ConstantTermVanishing
import Definitions.hex_47.hex_9b.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_AdjointRadical
import Definitions.hex_e0.hex_c7.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CuspidalNoRadicalFixed
import Definitions.hex_e8.hex_35.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_StandardMaximalParabolic
import Definitions.hex_c5.hex_69.Def_Development_AbelianVarietyTheory_BlockTheory_TwistedDiscreteSeries_CentralizerTensorForms
import Definitions.hex_3c.hex_8a.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_QuotientMeasureFibrationStatement
import Definitions.hex_aa.hex_b4.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_WeightedOrbitalIntegralTypeTestVanishStatement
import Definitions.hex_e8.hex_77.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_LeviIdempotentSplittingStatement
import Definitions.hex_4f.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsMulCommutativeCentRealUJ
import Definitions.hex_06.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsCyclicOfFiniteQuotient
import Definitions.hex_1f.hex_92.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_RegularSemisimpleTestVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Set Filter NumberField IsDedekindDomain
open GlobalTheory.AdelicU GlobalTheory.OpTrace GlobalTheory.Orb GlobalTheory.AutomorphicL2Unitary GlobalTheory.AutMult Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.IndefR.Mult
open GlobalTheory.IndefiniteRowSideFullHecke.PlusPolynomialRoots (IsTestData PPol Tor Phi PhiOK PhiReal ellKernel Gap NoFixed IsLatticeConj GeomExpansion EllipticPart TraceEq)
open GlobalTheory.PRep (IsAdmissible)
open GlobalTheory.TrMult
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.Chamber GlobalTheory.TruncKer GlobalTheory.Cusp
noncomputable section
open GlobalTheory GlobalTheory.TypesFactor
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) {n : ℕ}
  (J : Matrix (Fin n) (Fin n) E)

theorem GlobalTheory.TypesFactor.integrable_integrand (h : IsCMExt F E σ) (hJ : IsHermND σ J) (S : Finset (HeightOneSpectrum (𝓞 F)))
    {γ : GRat σ J} (hγ : IsRegSS γ.1.1) (ff : ∀ v, GLoc σ J v → ℂ) (hc : ∀ v : S, Continuous (ff v))
    (hs : ∀ v : S, HasCompactSupport (ff v)) {C : GAd σ J → ℂ} (hC : Continuous C)
    (hCi : LeftInv (cent (ratEmb σ J γ)) C) (dg : Measure (∀ v : S, GLoc σ J v)) [dg.IsHaarMeasure]
    (dt : Measure (cent (projAt σ J S (ratEmb σ J γ)))) [dt.IsHaarMeasure] :
    Integrable (descend (cent (projAt σ J S (ratEmb σ J γ)))
      fun x => C (embAt σ J S x) * ∏ v : S, ff v ((x v)⁻¹ * proj σ J v (ratEmb σ J γ) * x v))
      (quotMeas _ dt dg) := by sorry
