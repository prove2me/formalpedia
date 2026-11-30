-- Prove2me | Theorems.hex_a6.hex_96.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseRp_smul_bcV
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.hasseRp_smul_bcV
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:58:34.516344+00:00
-- url     : https://prove2.me/theorems/a696c0c4-7231-5297-9a8d-408057d249ac
-- title:
--   Etale Weight Gaps: hasse Rp smul bc V
-- statement:
--   The Etale Weight Gaps construction uses the hasse Rp smul bc V property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L629-L642
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L629-L642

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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.hasseRp_smul_bcV (β : Idx D j N →₀ ℕ) (k : Kp X la N) (v : X.Vl la) :
    hasseRp X la N β (k • bcV X la N v) = hasseKp X la N β k • bcV X la N v := by sorry
