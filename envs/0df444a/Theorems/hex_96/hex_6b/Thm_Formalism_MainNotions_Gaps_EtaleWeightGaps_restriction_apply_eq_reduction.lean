-- Prove2me | Theorems.hex_96.hex_6b.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_restriction_apply_eq_reduction
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.restriction_apply_eq_reduction
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T10:45:24.362207+00:00
-- url     : https://prove2.me/theorems/966b8d17-3514-5799-b5cc-f0ed587fd3e3
-- title:
--   Etale Weight Gaps: restriction apply eq reduction
-- statement:
--   The Etale Weight Gaps construction uses the restriction apply eq reduction property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RestrictionEqZeroIffMemVanishingFiltration.lean#L394-L395
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RestrictionEqZeroIffMemVanishingFiltration.lean#L394-L395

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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.restriction_apply_eq_reduction (u : WeightFamilies.Wt D j) (f : ↥(Vw X la N u)) :
    rho0 X la w u f = toA0K X la w u (toHK0 X la w u f) := by sorry
