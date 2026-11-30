-- Prove2me | Theorems.hex_70.hex_8a.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_reduction_eq_zero_iff_mem_ideal_smul
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.reduction_eq_zero_iff_mem_ideal_smul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T10:44:08.266561+00:00
-- url     : https://prove2.me/theorems/708a43c0-7d76-59a4-a2d6-d2bd1dc5a5d4
-- title:
--   Etale Weight Gaps: reduction eq zero iff mem ideal smul
-- statement:
--   The Etale Weight Gaps construction uses the reduction eq zero iff mem ideal smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RestrictionEqZeroIffMemVanishingFiltration.lean#L356-L358
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RestrictionEqZeroIffMemVanishingFiltration.lean#L356-L358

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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.reduction_eq_zero_iff_mem_ideal_smul (u : WeightFamilies.Wt D j) (x : ↥(HK X la w u)) : toA0K X la w u x = 0 ↔
    x ∈ Jid X la w • (⊤ : Submodule ↥(Frac0 X la w) ↥(HK X la w u)) := by sorry
