-- Prove2me | Theorems.hex_a4.hex_c3.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_rhoO_mem_of_upO
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.rhoO_mem_of_upO
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T19:58:48.201014+00:00
-- url     : https://prove2.me/theorems/a4c39c93-9637-51f3-ada8-27d5d03bdd0a
-- title:
--   Etale Weight Gaps: rho O mem of up O
-- statement:
--   The Etale Weight Gaps construction uses the rho O mem of up O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ReductionUniformizerSmulMem.lean#L176-L189
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ReductionUniformizerSmulMem.lean#L176-L189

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
variable {X : PJ D B P j} {wL wF : WeightFamilies.Wt D j} {T : ℕ} {G : GlobalFamilyData X (addL wF wL T) wL wF}
  {la : HeightOneSpectrum (𝓞 B.KO)} (Q : LocalPointData G la) (S : Scal B)

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.rhoO_mem_of_upO (Ds : Submodule (𝓞 B.KO) (B.Cusp j (addL wF wL T))) (m : PtsG G la → ℕ)
    (h : ∀ F ∈ Ds, rhoO G la (embV X la G.N _ F) ∈ Q.AAp T m) (f : ↥(Vw X la G.N (addL wF wL T)))
    (hf : (f : Rp X la G.N) ∈ upO X la G.N (X.emb _ Ds)) : rhoO G la f ∈ Q.AAp T m := by sorry
