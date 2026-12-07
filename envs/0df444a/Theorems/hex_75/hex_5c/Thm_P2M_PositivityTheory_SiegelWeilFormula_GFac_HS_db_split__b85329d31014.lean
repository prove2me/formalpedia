-- Prove2me | Theorems.hex_75.hex_5c.Thm_P2M_PositivityTheory_SiegelWeilFormula_GFac_HS_db_split__b85329d31014
-- name    : P2M_PositivityTheory_SiegelWeilFormula_GFac_HS_db_split__b85329d31014
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T19:39:27.917934+00:00
-- url     : https://prove2.me/theorems/755cca9d-3522-51cd-959e-8462ab05141b
-- title:
--   P2 M Positivity Theory Siegel Weil Formula GFac HS db split  b85329d31014: P2 M Positivity Theory Siegel Weil Formula GFac HS db split  b85329d31014
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula GFac HS db split  b85329d31014 construction uses the P2 M Positivity Theory Siegel Weil Formula GFac HS db split  b85329d31014 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerGlobalFactors/SigmaFiniteOfMp.lean#L59-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/WhittakerGlobalFactors/SigmaFiniteOfMp.lean#L59-L129

import Definitions.hex_d5.hex_61.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_MeasurableSetUH
import Definitions.hex_ff.hex_13.Def_CompanionTheory_SpectralGeometry_LocalGlobalProofs_AdelicAnalysis_ExistsStandardLocalMeasuresStatement
import Definitions.hex_59.hex_4d.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_WhittakerGlobalFactors_SigmaFiniteOfMp
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
import Theorems.hex_51.hex_95.Thm_ReciprocityTheory_L2DbarEstimates_Ck_db

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.GFac PositivityTheory.SiegelWeilFormula.GFac.HS
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory
open GlobalTheory.CompanionTheory.SiegelND.Coef (hermInf hermFin hermV latH intH hermMap)
open GlobalTheory.CompanionTheory.SW GlobalTheory.CompanionTheory.SW.HermSd
open scoped TensorProduct ENNReal NNReal Matrix
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
open GroundTheory.Global GroundTheory.Automorphic.GJMatrix GroundTheory.Heights₂.Theta GlobalTheory.CompanionTheory.Hypotheses₂.OneV.Fth
attribute [local instance 100000] GroundTheory.Global.measurableSpace_adeleRing GroundTheory.Global.measurableSpace_infiniteAdeleRing

theorem P2M_PositivityTheory_SiegelWeilFormula_GFac_HS_db_split__b85329d31014 (σ : E →ₐ[F] E) (hCM : IsCMExt F E σ) (ψ : AddChar (AF F) ℂ) (hψ : IsCharAF F ψ) (n : ℕ)
    (db : Measure (HermR (AF F) σ n)) (hdb : SdHerm F E σ (AF F) ψ n db)
    {d : ℕ} (b : Module.Basis (Fin d) F E) (l : Measure (InfiniteAdeleRing F)) (hH : l.IsAddHaarMeasure)
    (D : Set (Ainf F)) (hD : IsAddFundamentalDomain (GlobalTheory.CompanionTheory.Hypotheses₂.OneV.DxEuler.intInf F) D l) (hD1 : l D = 1)
    (lf : Measure (Af F)) (hlf : lf.IsAddHaarMeasure) (h1 : lf {x | ∀ v, x v ∈ v.adicCompletionIntegers F} = 1) :
    MeasurePreserving (fun S : HermR (AF F) σ n => (hInfR σ S, hFinR σ S)) db
      ((coordHerm (Ainf F) σ b l n).prod (coordHerm (Af F) σ b lf n)) := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«GFac».«HS».«db_split'» := P2M_PositivityTheory_SiegelWeilFormula_GFac_HS_db_split__b85329d31014
