-- Prove2me | Theorems.hex_b3.hex_ee.Thm_GlobalTheory_GalOne_ClassConj_exists_ideal_conj
-- name    : GlobalTheory.GalOne.ClassConj.exists_ideal_conj
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:39:41.557677+00:00
-- url     : https://prove2.me/theorems/b3ee0d89-deb2-5d13-8971-e0ffda5dc195
-- title:
--   Class Conj: exists ideal conj
-- statement:
--   The Class Conj construction uses the exists ideal conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EmbeddingConjugateOscillatorSixth.lean#L185-L294
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EmbeddingConjugateOscillatorSixth.lean#L185-L294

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
import Theorems.hex_a8.hex_f7.Thm_Formalism_MainNotions_Lnk_Mod_he
import Theorems.hex_37.hex_64.Thm_GlobalTheory_SegreCoord_RankOne_map
import Theorems.hex_bc.hex_2a.Thm_P2M_GlobalTheory_UnipotentInvariant_BiInvariant_what__0c48a7516dd9
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b
import Theorems.hex_10.hex_a4.Thm_ReciprocityTheory_L2DbarEstimates_Y_hy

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
set_option maxHeartbeats 1600000

theorem GlobalTheory.GalOne.ClassConj.exists_ideal_conj (V : HSp D) (hg : V.gram = 1) (hL : Bridge.hLat V 1 = Formalism.L2.Pj.stdLat D.host.E V.rank) (h : GA D V)
    (e : AE D) (P : Finset (HeightOneSpectrum (𝓞 D.host.E))) (y : (AE D)ˣ) (he : Formalism.IndefR.Datum.IsIdemSum e P)
    (hs : SuppAt e V h) (hy : IsDetAt e V h y) (b : ℕ) (hb : ∀ Q ∈ P, (b : 𝓞 D.host.E) ∉ Q.asIdeal)
    (c : (AE D)ˣ →* Circle) (χ : HChar D.host.E) (hc : ChrEq c χ)
    (hu : ∀ Q : HeightOneSpectrum (𝓞 D.host.E), (b : 𝓞 D.host.E) ∉ Q.asIdeal → χ.UnrAt Q)
    (hr : ∀ Q : HeightOneSpectrum (𝓞 D.host.E), GlobalTheory.IdemSupport.cP Q ≠ Q → ∀ k, χ.resFin (Q.under (𝓞 D.host.F)) k = 1)
    (σ : D.what₂.LL →+* ℂ) (η η' : (AE D)ˣ →* Circle) (hη : UnramEverywhere D η) (hC : IsEtaConj σ η η') :
    ∃ cc : Ideal (𝓞 D.host.E), cc ≠ ⊥ ∧ cc ⊔ cc.map (GlobalTheory.IdemSupport.cO D : 𝓞 D.host.E →+* 𝓞 D.host.E) = ⊤ ∧
      cc ⊔ Ideal.span {(b : 𝓞 D.host.E)} = ⊤ ∧
      Submodule.span (𝓞 D.host.E) (detSet (Bridge.hLat V (FWT.fin V h))) *
        idlE (cc.map (GlobalTheory.IdemSupport.cO D : 𝓞 D.host.E →+* 𝓞 D.host.E)) = idlE cc ∧
      ((c y : Circle) : ℂ) = ((χ.onId (cc : FractionalIdeal (𝓞 D.host.E)⁰ D.host.E) : ℂˣ) : ℂ) ∧
      ConjVal σ (((η y : Circle) : ℂ)⁻¹ * ((Real.sqrt (Ideal.absNorm cc : ℝ) : ℝ) : ℂ))
        (((η' y : Circle) : ℂ)⁻¹ * ((Real.sqrt (Ideal.absNorm cc : ℝ) : ℝ) : ℂ)) ∧ infPart D (y : AE D) = 1 := by sorry
