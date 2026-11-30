-- Prove2me | Theorems.hex_6b.hex_fc.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_coe_prod_sfr
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.coe_prod_sfr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T11:04:02.982897+00:00
-- url     : https://prove2.me/theorems/6bfc846a-7d74-46d3-becd-851424f78af0
-- title:
--   Etale Weight Gaps: coe prod sfr
-- statement:
--   The Etale Weight Gaps construction uses the coe prod sfr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RestrictionEqZeroIffMemVanishingFiltration.lean#L540-L547
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RestrictionEqZeroIffMemVanishingFiltration.lean#L540-L547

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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.coe_prod_sfr (α : Fin (WeightFamilies.dimY D j) → ℕ) :
    ((∏ i, sfr X la w i.succ ^ α i : ↥(Frac0 X la w)) : Lw X la w) = frac X la w (∑ i, α i) (secPow X la w α) := by sorry
