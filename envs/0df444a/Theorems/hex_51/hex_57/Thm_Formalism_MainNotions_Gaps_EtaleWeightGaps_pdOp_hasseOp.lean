-- Prove2me | Theorems.hex_51.hex_57.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_pdOp_hasseOp
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.pdOp_hasseOp
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:00:14.182593+00:00
-- url     : https://prove2.me/theorems/5157d16e-b132-5cc6-8034-6d75f46c421c
-- title:
--   Etale Weight Gaps: pd Op hasse Op
-- statement:
--   The Etale Weight Gaps construction uses the pd Op hasse Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L562-L563
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L562-L563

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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.pdOp_hasseOp (p : Idx D j N) (β : Idx D j N →₀ ℕ) (x : Op X la N) :
    pdOp X la N p (hasseOp X la N β x) = (β p + 1) • hasseOp X la N (β + Finsupp.single p 1) x := by sorry
