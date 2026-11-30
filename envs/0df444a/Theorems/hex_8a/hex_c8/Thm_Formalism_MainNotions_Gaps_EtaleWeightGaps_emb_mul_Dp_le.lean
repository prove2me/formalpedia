-- Prove2me | Theorems.hex_8a.hex_c8.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_emb_mul_Dp_le
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.emb_mul_Dp_le
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T19:57:58.158178+00:00
-- url     : https://prove2.me/theorems/8ac82a5e-25c2-5431-ac80-b3bcf5d93d99
-- title:
--   Etale Weight Gaps: emb mul Dp le
-- statement:
--   The Etale Weight Gaps construction uses the emb mul Dp le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ReductionUniformizerSmulMem.lean#L57-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ReductionUniformizerSmulMem.lean#L57-L65

import Definitions.hex_94.hex_ed.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ZeroGeneratorsLeThetaSpan
import Definitions.hex_55.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseOrdBd
import Definitions.hex_6f.hex_b8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HassePresH
import Definitions.hex_d3.hex_17.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FinitePtsOfCurve
import Definitions.hex_f4.hex_53.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ReductionUniformizerSmulMem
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
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {ι : Type*} (y : ι → X.Pt la)

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.emb_mul_Dp_le {wL : WeightFamilies.Wt D j} (W : Submodule (𝓞 B.KO) (B.Cusp j wL)) (ν : ι → ℝ)
    (hW : W ≤ Dp X la y wL ν) (u : WeightFamilies.Wt D j) (t : ι → ℝ) :
    X.emb wL W * X.emb u (Dp X la y u t) ≤ X.emb (wadd wL u) (Dp X la y (wadd wL u) fun ζ => ν ζ + t ζ) := by sorry
