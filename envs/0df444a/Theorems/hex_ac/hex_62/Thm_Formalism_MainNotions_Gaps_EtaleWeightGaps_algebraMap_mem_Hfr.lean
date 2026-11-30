-- Prove2me | Theorems.hex_ac.hex_62.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_algebraMap_mem_Hfr
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.algebraMap_mem_Hfr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:58:44.336602+00:00
-- url     : https://prove2.me/theorems/ac62bd6b-76e3-5c0f-b43c-b7004d54b1c9
-- title:
--   Etale Weight Gaps: algebra Map mem Hfr
-- statement:
--   The Etale Weight Gaps construction uses the algebra Map mem Hfr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RestrictionEqZeroIffMemVanishingFiltration.lean#L180-L183
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RestrictionEqZeroIffMemVanishingFiltration.lean#L180-L183

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_76.hex_1d.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_RestrictionEqZeroIffMemVanishingFiltration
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
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.algebraMap_mem_Hfr {u : WeightFamilies.Wt D j} {g : Rp X la N} (hg : g ∈ Vw X la N u) :
    algebraMap (Rp X la N) (Lw X la w) g ∈ Hfr X la w u := by sorry
