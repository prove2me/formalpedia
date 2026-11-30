-- Prove2me | Theorems.hex_4e.hex_cc.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_sec_mem_upO
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.sec_mem_upO
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T15:14:41.399525+00:00
-- url     : https://prove2.me/theorems/4ecc07a2-2cd0-5beb-8542-dabb6b3c2f2c
-- title:
--   Etale Weight Gaps: sec mem up O
-- statement:
--   The Etale Weight Gaps construction uses the sec mem up O property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ZeroGeneratorsLeThetaSpan.lean#L64-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ZeroGeneratorsLeThetaSpan.lean#L64-L68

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
variable {X : PJ D B P j} (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)
  {W : Submodule (𝓞 B.KO) (B.Cusp j wL)}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.sec_mem_upO (hw : ∀ k, w k ∈ W) (i : Fin (WeightFamilies.dimY D j + 1)) : sec X la w i ∈ upO X la N (X.emb wL W) := by sorry
