-- Prove2me | Theorems.hex_71.hex_22.Thm_UpperTheory_Gal_KunnethLefschetz_G_blTop
-- name    : UpperTheory.Gal.KunnethLefschetz.G.blTop
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:16:23.046289+00:00
-- url     : https://prove2.me/theorems/71226524-d164-5dd6-a9a9-5c0ad8d45d25
-- title:
--   G: bl Top
-- statement:
--   The G construction uses the bl Top property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/EtaleCharts/PolynomialChartSpans/BlowUpTop.lean#L12-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/KunnethLefschetz/EtaleCharts/PolynomialChartSpans/BlowUpTop.lean#L12-L51

import Definitions.hex_d4.hex_d4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_FinCover
import Definitions.hex_84.hex_a0.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_ProjProd
import Definitions.hex_3b.hex_c9.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_CrossOfRel
import Definitions.hex_cd.hex_3f.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_BlowUpOff
import Definitions.hex_40.hex_90.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_BlowUpSmooth
import Definitions.hex_9c.hex_c4.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_ExSmooth
import Definitions.hex_3f.hex_68.Def_Development_ResolutionOfSingularities_Foundations_Blowup_BlowupExistence
import Definitions.hex_76.hex_81.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_KunnethLefschetz_EtaleCharts_PolynomialChartSpans_BlowUpTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Geo.Tor UpperTheory.Gal.DifferentialFormSections
open FunctorialResolution.Blowup

theorem UpperTheory.Gal.KunnethLefschetz.G.blTop :
    UpperTheory.Gal.KunnethLefschetz.G.BlowUpTop := by sorry
