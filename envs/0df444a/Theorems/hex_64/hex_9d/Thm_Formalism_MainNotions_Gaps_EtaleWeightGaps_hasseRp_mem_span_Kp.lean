-- Prove2me | Theorems.hex_64.hex_9d.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseRp_mem_span_Kp
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.hasseRp_mem_span_Kp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:58:28.035327+00:00
-- url     : https://prove2.me/theorems/649d3ea0-1c12-58da-bbee-dec0241ac771
-- title:
--   Etale Weight Gaps: hasse Rp mem span Kp
-- statement:
--   The Etale Weight Gaps construction uses the hasse Rp mem span Kp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L698-L711
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L698-L711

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
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) {N : ℕ}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.hasseRp_mem_span_Kp {T : Set (Rp X la N)} (hT : ∀ t ∈ T, Tay.IsCst (tayRp X la N) t) {x : Rp X la N}
    (hx : x ∈ Submodule.span (Kp X la N) T) (β : Idx D j N →₀ ℕ) :
    hasseRp X la N β x ∈ Submodule.span (Kp X la N) T := by sorry
