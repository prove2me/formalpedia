-- Prove2me | Theorems.hex_cb.hex_02.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_mem_JHs
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.mem_JHs
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T10:44:43.56448+00:00
-- url     : https://prove2.me/theorems/cb021cc2-c1e0-56c7-b775-bceb661ac38b
-- title:
--   Etale Weight Gaps: mem JHs
-- statement:
--   The Etale Weight Gaps construction uses the mem JHs property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RestrictionEqZeroIffMemVanishingFiltration.lean#L523-L524
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RestrictionEqZeroIffMemVanishingFiltration.lean#L523-L524

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_76.hex_1d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RestrictionEqZeroIffMemVanishingFiltration
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.mem_JHs {u : WeightFamilies.Wt D j} {a : ℕ} {x : Lw X la w} :
    x ∈ JHs X la w u a ↔ ∃ n : ℕ, ∃ m ∈ Mon X la w u a n, x = frac X la w (n + a) m := by sorry
