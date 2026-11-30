-- Prove2me | Theorems.hex_b3.hex_bb.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseRp_mul
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.hasseRp_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:58:31.110206+00:00
-- url     : https://prove2.me/theorems/b3bbfd7b-c93b-54cd-baba-1e3ea0f2e01a
-- title:
--   Etale Weight Gaps: hasse Rp mul
-- statement:
--   The Etale Weight Gaps construction uses the hasse Rp mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L614-L615
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L614-L615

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
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ)
variable {N}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.hasseRp_mul (β : Idx D j N →₀ ℕ) (x y : Rp X la N) : hasseRp X la N β (x * y) =
    ∑ q ∈ antidiagonal β, hasseRp X la N q.1 x * hasseRp X la N q.2 y := by sorry
