-- Prove2me | Theorems.hex_76.hex_04.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_exists_weightZero_fraction_eq
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.exists_weightZero_fraction_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:58:19.380763+00:00
-- url     : https://prove2.me/theorems/760440e5-7e69-55c9-9776-c3d2173a92e3
-- title:
--   Etale Weight Gaps: exists weight Zero fraction eq
-- statement:
--   The Etale Weight Gaps construction uses the exists weight Zero fraction eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RestrictionEqZeroIffMemVanishingFiltration.lean#L421-L424
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RestrictionEqZeroIffMemVanishingFiltration.lean#L421-L424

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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.exists_weightZero_fraction_eq (c : ↥(Frac0 X la w)) :
    ∃ (k : ℕ) (g : ↥(Vw X la N (addL (wt0 D j) wL k))), fr0 X la w k g = c := by sorry
