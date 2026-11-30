-- Prove2me | Theorems.hex_6f.hex_1a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_mem_span_emb_iff
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.mem_span_emb_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T19:58:15.883532+00:00
-- url     : https://prove2.me/theorems/6f1a96ca-0257-54e9-b998-736cb7c92789
-- title:
--   Etale Weight Gaps: mem span emb iff
-- statement:
--   The Etale Weight Gaps construction uses the mem span emb iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ZeroGeneratorsLeThetaSpan.lean#L42-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ZeroGeneratorsLeThetaSpan.lean#L42-L55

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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.mem_span_emb_iff {ka : WeightFamilies.Wt D j} {M : Submodule (𝓞 B.KO) X.Forms} (hM : M ≤ X.Msup ka) (f : ↥(Vw X la N ka)) :
    f ∈ Submodule.span (Op X la N) {f : ↥(Vw X la N ka) | ∃ F ∈ M, (f : Rp X la N) = emb X la N F} ↔
      (f : Rp X la N) ∈ upO X la N M := by sorry
