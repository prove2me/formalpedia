-- Prove2me | Theorems.hex_94.hex_83.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_upO_mul_le
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.upO_mul_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:21:45.519664+00:00
-- url     : https://prove2.me/theorems/9483f836-a4f3-4d8d-b44a-584b76bc3bc6
-- title:
--   Etale Weight Gaps: up O mul le
-- statement:
--   The Etale Weight Gaps construction uses the up O mul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ZeroGeneratorsLeThetaSpan.lean#L26-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ZeroGeneratorsLeThetaSpan.lean#L26-L31

import Definitions.hex_8b.hex_27.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_IntegralFormsEqSpan
import Definitions.hex_94.hex_ed.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ZeroGeneratorsLeThetaSpan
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
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ)
variable {X}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.upO_mul_le (A A' : Submodule (𝓞 B.KO) X.Forms) : upO X la N A * upO X la N A' ≤ upO X la N (A * A') := by sorry
