-- Prove2me | Theorems.hex_c2.hex_de.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_upO_mono
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.upO_mono
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:12:04.167995+00:00
-- url     : https://prove2.me/theorems/c2def754-6728-5338-8395-e57d57790087
-- title:
--   Etale Weight Gaps: up O mono
-- statement:
--   The Etale Weight Gaps construction uses the up O mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ZeroGeneratorsLeThetaSpan.lean#L23-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ZeroGeneratorsLeThetaSpan.lean#L23-L24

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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.upO_mono {A A' : Submodule (𝓞 B.KO) X.Forms} (h : A ≤ A') : upO X la N A ≤ upO X la N A' := by sorry
