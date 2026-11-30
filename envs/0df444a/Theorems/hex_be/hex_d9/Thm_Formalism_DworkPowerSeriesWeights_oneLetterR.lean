-- Prove2me | Theorems.hex_be.hex_d9.Thm_Formalism_DworkPowerSeriesWeights_oneLetterR
-- name    : Formalism.DworkPowerSeriesWeights.oneLetterR
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T17:59:30.272956+00:00
-- url     : https://prove2.me/theorems/bed9d74a-f01d-4b1f-95b6-855643b4291c
-- title:
--   Dwork Power Series Weights: one Letter R
-- statement:
--   The Dwork Power Series Weights construction uses the one Letter R property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/OneLetterRadius.lean#L23-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/GaussJetBounds/OneLetterRadius.lean#L23-L25

import Definitions.hex_ba.hex_d3.Def_Formalism_GaussJetBounds_GaussJetProofs_SubstitutionWeightBound
import Definitions.hex_78.hex_6d.Def_Formalism_GaussJetBounds_GaussJetProofs_LogarithmWeightComparison
import Definitions.hex_31.hex_18.Def_Formalism_GaussJetBounds_GaussJetProofs_NormNatCastEqPowPadicValNat
import Definitions.hex_d9.hex_b4.Def_Formalism_GaussJetBounds_GaussJetProofs_OneLetterRadiusIdentity
import Definitions.hex_3c.hex_57.Def_Formalism_GaussJetBounds_GaussJetProofs_PureCrossTermWeight
import Definitions.hex_87.hex_5f.Def_Formalism_GaussJetBounds_GaussJetProofs_LogStep
import Definitions.hex_94.hex_af.Def_Formalism_GaussJetBounds_GaussJetProofs_SwappedParitySeriesBinomialForm
import Definitions.hex_3c.hex_a2.Def_Formalism_GaussJetBounds_GaussJetProofs_ExistsNeZeroOfFinsumNeZero
import Definitions.hex_44.hex_64.Def_Formalism_GaussJetBounds_GaussJetProofs_ConstantCoeffEvenDerivativeEqZero
import Definitions.hex_ed.hex_05.Def_Formalism_GaussJetBounds_GaussJetProofs_AsmRDotAddRight
import Definitions.hex_21.hex_eb.Def_Formalism_GaussJetBounds_GaussJetProofs_AsmOne
import Definitions.hex_bf.hex_33.Def_Formalism_GaussJetBounds_OneLetterRadius
import Theorems.hex_86.hex_b0.Thm_P2M_UpperTheory_Reformulated_B_Qi22_homW_prod__0e07eaea3260
import Theorems.hex_35.hex_4e.Thm_P2M_UpperTheory_Reformulated_B_Qk29_wtGe_prod__77285e911b46

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
universe u v
open Formalism Formalism.DworkPowerSeriesWeights

theorem Formalism.DworkPowerSeriesWeights.oneLetterR : OneLetterR.{u, v} := by sorry
