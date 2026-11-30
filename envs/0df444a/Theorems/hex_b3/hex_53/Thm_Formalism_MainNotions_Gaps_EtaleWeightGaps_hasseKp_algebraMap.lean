-- Prove2me | Theorems.hex_b3.hex_53.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseKp_algebraMap
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.hasseKp_algebraMap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T11:01:08.342796+00:00
-- url     : https://prove2.me/theorems/b353a212-fa06-5389-96b1-76319b728291
-- title:
--   Etale Weight Gaps: hasse Kp algebra Map
-- statement:
--   The Etale Weight Gaps construction uses the hasse Kp algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L600-L602
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L600-L602

import Definitions.hex_18.hex_31.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_AlgebraMapOlInjective
import Definitions.hex_49.hex_ee.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_HasseKpAlgebraMapKl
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
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.EtaleWeightGaps
open Formalism.MainNotions.WeightAlgebra Formalism.BasicNotions NumberField IsDedekindDomain Module TensorProduct
variable {D : D7} {B : WeightFamilies.Prov D} {P : ModuliIntegralCharts.Prov D} {j : ℕ}
open Finset.HasAntidiagonal
variable (X : PJ D B P j) (la : HeightOneSpectrum (𝓞 B.KO)) (N : ℕ)
variable {N}

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.hasseKp_algebraMap (β : Idx D j N →₀ ℕ) (x : Op X la N) :
    hasseKp X la N β (algebraMap (Op X la N) (Kp X la N) x) =
      algebraMap (Op X la N) (Kp X la N) (hasseOp X la N β x) := by sorry
