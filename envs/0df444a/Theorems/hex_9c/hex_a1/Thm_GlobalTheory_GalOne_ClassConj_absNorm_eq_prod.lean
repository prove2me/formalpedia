-- Prove2me | Theorems.hex_9c.hex_a1.Thm_GlobalTheory_GalOne_ClassConj_absNorm_eq_prod
-- name    : GlobalTheory.GalOne.ClassConj.absNorm_eq_prod
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:39:03.168668+00:00
-- url     : https://prove2.me/theorems/9ca1abdf-4d2d-534d-9383-cff89786f2b5
-- title:
--   Class Conj: abs Norm eq prod
-- statement:
--   The Class Conj construction uses the abs Norm eq prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EmbeddingConjugateOscillatorSixth.lean#L111-L139
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EmbeddingConjugateOscillatorSixth.lean#L111-L139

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
import Theorems.hex_b7.hex_10.Thm_ReciprocityTheory_ChartRestriction_G_FD_PackingSeparation_count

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

theorem GlobalTheory.GalOne.ClassConj.absNorm_eq_prod (cc : Ideal (𝓞 D.host.E)) (c0 : cc ≠ ⊥) (δ : HeightOneSpectrum (𝓞 D.host.E) → ℤ)
    (hI : ∀ Q, FractionalIdeal.count D.host.E Q (cc : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) = max (δ Q) 0)
    (P : Finset (HeightOneSpectrum (𝓞 D.host.E))) (hP : ∀ Q ∈ P, GlobalTheory.IdemSupport.cP Q ∉ P)
    (h0 : ∀ Q, Q ∉ P → GlobalTheory.IdemSupport.cP Q ∉ P → δ Q = 0) (hδ : ∀ Q, δ (GlobalTheory.IdemSupport.cP Q) = -δ Q) :
    (Ideal.absNorm cc : ℚ) = ∏ Q ∈ P, (Ideal.absNorm Q.asIdeal : ℚ) ^ (δ Q).natAbs := by sorry
