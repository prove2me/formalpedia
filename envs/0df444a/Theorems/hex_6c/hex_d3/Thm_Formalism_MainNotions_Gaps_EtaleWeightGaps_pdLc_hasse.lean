-- Prove2me | Theorems.hex_6c.hex_d3.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_pdLc_hasse
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.pdLc_hasse
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:00:11.461266+00:00
-- url     : https://prove2.me/theorems/6cd34568-ce7a-592e-b533-82bdbe65463e
-- title:
--   Etale Weight Gaps: pd Lc hasse
-- statement:
--   The Etale Weight Gaps construction uses the pd Lc hasse property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L781-L782
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L781-L782

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
open Finset.HasAntidiagonal
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ} {wL : WeightFamilies.Wt D j} (w : Fin N → B.Cusp j wL)

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.pdLc_hasse (p : Idx D j N) (β : Idx D j N →₀ ℕ) (x : Lc X la w) :
    pdLc X la w p (hasse X la w β x) = (β p + 1) • hasse X la w (β + Finsupp.single p 1) x := by sorry
