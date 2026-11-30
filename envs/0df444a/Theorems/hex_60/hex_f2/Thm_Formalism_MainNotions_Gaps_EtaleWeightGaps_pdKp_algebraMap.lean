-- Prove2me | Theorems.hex_60.hex_f2.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_pdKp_algebraMap
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.pdKp_algebraMap
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:59:54.526214+00:00
-- url     : https://prove2.me/theorems/60f2e6f5-833e-51f9-9a08-2c9ac0802385
-- title:
--   Etale Weight Gaps: pd Kp algebra Map
-- statement:
--   The Etale Weight Gaps construction uses the pd Kp algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L604-L605
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L604-L605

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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.pdKp_algebraMap (p : Idx D j N) (x : Op X la N) :
    pdKp X la N p (algebraMap (Op X la N) (Kp X la N) x) = algebraMap (Op X la N) (Kp X la N) (pdOp X la N p x) := by sorry
