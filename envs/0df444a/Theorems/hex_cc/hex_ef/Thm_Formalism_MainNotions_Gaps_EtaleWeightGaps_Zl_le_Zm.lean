-- Prove2me | Theorems.hex_cc.hex_ef.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_Zl_le_Zm
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.Zl_le_Zm
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T20:03:18.092515+00:00
-- url     : https://prove2.me/theorems/ccef8a3c-7ee3-5feb-b7bb-d330504f6319
-- title:
--   Etale Weight Gaps: Zl le Zm
-- statement:
--   The Etale Weight Gaps construction uses the Zl le Zm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/GeneratorsLeRestrictedSpan.lean#L56-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/GeneratorsLeRestrictedSpan.lean#L56-L57

import Definitions.hex_f4.hex_53.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ReductionUniformizerSmulMem
import Definitions.hex_a1.hex_e8.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_GeneratorsLeRestrictedSpan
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
variable {X : PJ D B P j} {wL wF : WeightFamilies.Wt D j} {T : ℕ} (G : GlobalFamilyData X (addL wF wL T) wL wF)
  (la : HeightOneSpectrum (𝓞 B.KO))

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.Zl_le_Zm (h : Zl G la ≤ M1 X la G.N (addL wF wL T)) : Zl G la ≤ Zm G la := by sorry
