-- Prove2me | Theorems.hex_5c.hex_6b.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_WKres_toWK
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.WKres_toWK
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:58:02.825355+00:00
-- url     : https://prove2.me/theorems/5c6b9ffc-f0f7-5a11-90f8-5127fd5770ef
-- title:
--   Etale Weight Gaps: WKres to WK
-- statement:
--   The Etale Weight Gaps construction uses the WKres to WK property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RestrictionEqZeroIffMemVanishingFiltration.lean#L631-L632
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/RestrictionEqZeroIffMemVanishingFiltration.lean#L631-L632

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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.WKres_toWK (u : WeightFamilies.Wt D j) {a b : ℕ} (h : a ≤ b) (x : ↥(HK X la w u)) :
    WKres X la w u h (toWK X la w u b x) = toWK X la w u a x := by sorry
