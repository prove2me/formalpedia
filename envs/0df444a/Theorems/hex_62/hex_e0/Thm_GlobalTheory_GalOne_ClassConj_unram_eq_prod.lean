-- Prove2me | Theorems.hex_62.hex_e0.Thm_GlobalTheory_GalOne_ClassConj_unram_eq_prod
-- name    : GlobalTheory.GalOne.ClassConj.unram_eq_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:38:54.487774+00:00
-- url     : https://prove2.me/theorems/62e02bdc-ea24-59eb-b582-fb7cca195aef
-- title:
--   Class Conj: unram eq prod
-- statement:
--   The Class Conj construction uses the unram eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EmbeddingConjugateOscillatorSixth.lean#L28-L94
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EmbeddingConjugateOscillatorSixth.lean#L28-L94

import Mathlib
import Definitions.hex_d0.hex_41.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrAtEmb
import Definitions.hex_b0.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_MarkAd
import Definitions.hex_12.hex_d1.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSmoothVector
import Definitions.hex_9a.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_OmegaFormPeriodRelation
import Definitions.hex_fc.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EtaCharacterUnramified
import Definitions.hex_c5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OscillatorModelValuesThird
import Definitions.hex_d8.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaAtOfIsEtaConj
import Definitions.hex_ff.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_AbsNormSqOfMulConjEqDifferentIdeal
import Definitions.hex_37.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EmbeddingConjugateOscillatorSixth
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.L2.DIV Formalism.IndefR Formalism.IndefR.Datum Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.FWT Formalism.L2.Pj
open MeasureTheory IsDedekindDomain NumberField Matrix
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr GlobalTheory.Dict GlobalTheory.ClsVal
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (Datum Level Moduli Coeff SABMap)
open GlobalTheory.SW hiding Level
open scoped TensorProduct ComplexConjugate nonZeroDivisors
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory.OneMapRef GlobalTheory.WeilParts GlobalTheory.IndefiniteRowSideFullHecke.WeilGramSignature GlobalTheory.GalLift GlobalTheory.GalOne
open GlobalTheory GlobalTheory.GalOne GlobalTheory.GalOne.ClassConj
open Formalism.L2.JoinChr Formalism.L2.Host
variable {D : D7}

theorem GlobalTheory.GalOne.ClassConj.unram_eq_prod (ι : (Af D.host.F ⊗[D.host.F] D.host.E) ≃+* FiniteAdeleRing (𝓞 D.host.E) D.host.E)
    (h1 : ∀ x : D.host.E, ι ((1 : Af D.host.F) ⊗ₜ[D.host.F] x) = algebraMap D.host.E (FiniteAdeleRing (𝓞 D.host.E) D.host.E) x)
    (h2 : ∀ y, y ∈ intAE D ↔ ∀ P : HeightOneSpectrum (𝓞 D.host.E), Valued.v (ι y P) ≤ 1)
    (η : (AE D)ˣ →* Circle) (hη : UnramEverywhere D η) (P : Finset (HeightOneSpectrum (𝓞 D.host.E)))
    (es : HeightOneSpectrum (𝓞 D.host.E) → AE D) (xs : HeightOneSpectrum (𝓞 D.host.E) → (AE D)ˣ)
    (hes : ∀ Q ∈ P, IsPlIdem D (es Q) Q ∧ ((xs Q : (AE D)ˣ) : AE D) = locE D (es Q) ((unif Q : D.host.Eˣ) : D.host.E))
    (δ : HeightOneSpectrum (𝓞 D.host.E) → ℤ) (x : (AE D)ˣ) (hx : infPart D (x : AE D) = 1)
    (hv : ∀ Q ∈ P, Valued.v (ι (finPart D (x : AE D)) Q) = WithZero.exp (-δ Q))
    (hoff : ∀ Q, Q ∉ P → ι (finPart D (x : AE D)) Q = 1) :
    η x = ∏ Q ∈ P, η (xs Q) ^ δ Q := by sorry
