-- Prove2me | Theorems.hex_d1.hex_58.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseRp_eq_rTensor
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.hasseRp_eq_rTensor
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:58:27.892908+00:00
-- url     : https://prove2.me/theorems/d158cb33-923b-5dde-a654-a3621309a298
-- title:
--   Etale Weight Gaps: hasse Rp eq r Tensor
-- statement:
--   The Etale Weight Gaps construction uses the hasse Rp eq r Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L624-L627
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L624-L627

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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.hasseRp_eq_rTensor (β : Idx D j N →₀ ℕ) :
    hasseRp X la N β = LinearMap.rTensor (X.Vl la) (hasseKp X la N β) := by sorry
