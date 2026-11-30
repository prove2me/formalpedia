-- Prove2me | Theorems.hex_85.hex_01.Thm_P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_lw_nonneg__ef3dd6463834
-- name    : P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_lw_nonneg__ef3dd6463834
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:03:54.751796+00:00
-- url     : https://prove2.me/theorems/85017030-ca8a-58bc-abac-779147d34efc
-- title:
--   P2 M Formalism Main Notions Gaps Etale Weight Gaps lw nonneg  ef3dd6463834: P2 M Formalism Main Notions Gaps Etale Weight Gaps lw nonneg  ef3dd6463834
-- statement:
--   The P2 M Formalism Main Notions Gaps Etale Weight Gaps lw nonneg  ef3dd6463834 construction uses the P2 M Formalism Main Notions Gaps Etale Weight Gaps lw nonneg  ef3dd6463834 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ModulusPosOfThirdHypothesis.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ModulusPosOfThirdHypothesis.lean#L11-L13

import Definitions.hex_6f.hex_d1.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_PublishedIntClosHolds
import Definitions.hex_53.hex_40.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ModulusPosOfThirdHypothesis
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}

theorem P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_lw_nonneg__ef3dd6463834 (K : Type) [Field K] [NumberField K] (la : HeightOneSpectrum (𝓞 K)) : 0 ≤ lw K la := by sorry

alias «Formalism».«MainNotions».«Gaps».«EtaleWeightGaps».«lw_nonneg'» := P2M_Formalism_MainNotions_Gaps_EtaleWeightGaps_lw_nonneg__ef3dd6463834
