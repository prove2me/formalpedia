-- Prove2me | Theorems.hex_cc.hex_e7.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_mem_thetaSpan_iff
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.mem_thetaSpan_iff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:15:02.617474+00:00
-- url     : https://prove2.me/theorems/cce77193-eebe-5fb7-87cd-4d7fa60e9dd5
-- title:
--   Etale Weight Gaps: mem theta Span iff
-- statement:
--   The Etale Weight Gaps construction uses the mem theta Span iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ZeroGeneratorsLeThetaSpan.lean#L103-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ZeroGeneratorsLeThetaSpan.lean#L103-L107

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
variable {X : PJ D B P j} {wL wF : WeightFamilies.Wt D j} {T : ℕ} (G : GlobalFamilyData X (addL wF wL T) wL wF)
  (la : HeightOneSpectrum (𝓞 B.KO)) (S : Scal B)

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.mem_thetaSpan_iff (hΘ : X.Theta S (addL wF wL T) wL wF T ≤ X.Msup (addL wF wL T))
    (f : ↥(Vw X la G.N (addL wF wL T))) : f ∈ Th1 X la G.N (addL wF wL T) S wL wF T ↔
      (f : Rp X la G.N) ∈ upO X la G.N (X.Theta S (addL wF wL T) wL wF T) := by sorry
