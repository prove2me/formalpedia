-- Prove2me | Theorems.hex_8f.hex_5f.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_ProductBounds_proof_6585fccd35e0
-- name    : P2M_GroundTheory_Heights__Heights_AnalyticLimit_ProductBounds_proof_6585fccd35e0
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:49:47.01506+00:00
-- url     : https://prove2.me/theorems/8f5ffb51-dbdb-5922-b073-a26ce218ba6b
-- title:
--   P2 M Ground Theory Heights  Heights Analytic Limit Product Bounds proof 6585fccd35e0: P2 M Ground Theory Heights  Heights Analytic Limit Product Bounds proof 6585fccd35e0
-- statement:
--   The P2 M Ground Theory Heights  Heights Analytic Limit Product Bounds proof 6585fccd35e0 construction uses the P2 M Ground Theory Heights  Heights Analytic Limit Product Bounds proof 6585fccd35e0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PProductBounds.lean#L17-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/AnalyticLimit/PProductBounds.lean#L17-L44

import Mathlib
import Definitions.hex_ad.hex_55.Def_ReciprocityTheory_AnalyticForms_PotentialTheory_ProjectiveLineFubiniStudyFacts
import Definitions.hex_c5.hex_9a.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_Objects
import Definitions.hex_cf.hex_a4.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PDivisorNull
import Definitions.hex_ae.hex_63.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StProductBounds
import Definitions.hex_73.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListProductMass
import Definitions.hex_b8.hex_9b.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_StListTailLogSmooth
import Definitions.hex_da.hex_6e.Def_GroundTheory_HeightsAndTheta_Heights_AnalyticLimit_PProductBounds
import Theorems.hex_44.hex_13.Thm_P2M_GroundTheory_Heights__Heights_AnalyticLimit_DivisorNull_proof_760188f596ab
import Theorems.hex_ff.hex_38.Thm_ReciprocityTheory_AnForm_M_isPotentialAdd
import Theorems.hex_e5.hex_2a.Thm_ReciprocityTheory_AnForm_M_isPotential_ofFun
import Theorems.hex_d7.hex_7b.Thm_ReciprocityTheory_AnForm_M_mIntCongrNull
import Theorems.hex_3d.hex_0c.Thm_ReciprocityTheory_AnForm_M_mIntegrableCont
import Theorems.hex_1c.hex_32.Thm_ReciprocityTheory_AnForm_M_massIndep

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.AnalyticLimit
open MeasureTheory
open ReciprocityTheory.AnForm.M (FinHolAtlas LocPot IsPotential mInt MIntegrable isPotentialAdd
  isPotential_ofFun mIntCongrNull massIndep mIntegrableCont)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Regular (RegChartData)

theorem P2M_GroundTheory_Heights__Heights_AnalyticLimit_ProductBounds_proof_6585fccd35e0 (hM : ListProductMass.Statement) (hT : ListTailLogSmooth.Statement) :
    ProductBounds.Statement := by sorry

alias «GroundTheory».«Heights₂».«Heights».«AnalyticLimit».«ProductBounds».«proof» := P2M_GroundTheory_Heights__Heights_AnalyticLimit_ProductBounds_proof_6585fccd35e0
