-- Prove2me | Theorems.hex_ab.hex_25.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasse_smul_Kl
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.hasse_smul_Kl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:58:18.207757+00:00
-- url     : https://prove2.me/theorems/ab2508d4-83be-5a9d-b04a-b7f09791b3b9
-- title:
--   Etale Weight Gaps: hasse smul Kl
-- statement:
--   The Etale Weight Gaps construction uses the hasse smul Kl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ReductionUniformizerSmulMem.lean#L112-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ReductionUniformizerSmulMem.lean#L112-L115

import Definitions.hex_94.hex_ed.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ZeroGeneratorsLeThetaSpan
import Definitions.hex_55.hex_54.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HasseOrdBd
import Definitions.hex_6f.hex_b8.Def_Formalism_PeriodIntegrals_OrbitalBoundsConclusion_HassePresH
import Definitions.hex_d3.hex_17.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_FinitePtsOfCurve
import Definitions.hex_f4.hex_53.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ReductionUniformizerSmulMem
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
variable {X : PJ D B P j} {wL wF : WeightFamilies.Wt D j} {T : ℕ} {G : GlobalFamilyData X (addL wF wL T) wL wF}
  {la : HeightOneSpectrum (𝓞 B.KO)} (Q : LocalPointData G la) (S : Scal B)

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.hasse_smul_Kl (β : Idx D j G.N →₀ ℕ) (c0 : X.Kl la) (z : Lc X la G.w) :
    hasse X la G.w β ((algebraMap (X.Kl la) (Kp X la G.N) c0) • z) =
      (algebraMap (X.Kl la) (Kp X la G.N) c0) • hasse X la G.w β z := by sorry
