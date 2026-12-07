-- Prove2me | Theorems.hex_65.hex_70.Thm_P2M_PositivityTheory_SiegelWeilFormula_KFPB_exists_nuf__c71c2369a13e
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KFPB_exists_nuf__c71c2369a13e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:28:15.140895+00:00
-- url     : https://prove2.me/theorems/65700387-bec5-5a46-913c-d89acf1b9235
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KFPB exists nuf  c71c2369a13e: P2 M Positivity Theory Siegel Weil Formula KFPB exists nuf  c71c2369a13e
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KFPB exists nuf  c71c2369a13e construction uses the P2 M Positivity Theory Siegel Weil Formula KFPB exists nuf  c71c2369a13e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/PolynomialGaussianIntegrals/IntegralJnp.lean#L32-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/PolynomialGaussianIntegrals/IntegralJnp.lean#L32-L36

import Definitions.hex_cd.hex_bb.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_PolynomialGaussianIntegrals_ContinuousLoc
import Definitions.hex_ca.hex_ee.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_PolynomialGaussianIntegrals_IntegralJnp
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_9c.hex_3d.Thm_GlobalTheory_SqZero_UnitInChart_map
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct NNReal Matrix SchwartzMap Classical InnerProductSpace
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.Rg.Sw
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KFPB
open PositivityTheory.SiegelWeilFormula.KFP
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : SD σ}

theorem P2M_PositivityTheory_SiegelWeilFormula_KFPB_exists_nuf__c71c2369a13e (R : RD d) : ∃ νf : Measure (Yf d), νf.IsAddHaarMeasure ∧
    (Measure.map (fun p : Vw d × Yf d => jn R p.1 p.2) ((volume : Measure (Vw d)).prod νf)).IsAddHaarMeasure := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KFPB».«exists_nuf'» := P2M_PositivityTheory_SiegelWeilFormula_KFPB_exists_nuf__c71c2369a13e
