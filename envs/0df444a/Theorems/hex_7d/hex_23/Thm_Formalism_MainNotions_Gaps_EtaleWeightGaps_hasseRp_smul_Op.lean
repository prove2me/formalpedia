-- Prove2me | Theorems.hex_7d.hex_23.Thm_Formalism_MainNotions_Gaps_EtaleWeightGaps_hasseRp_smul_Op
-- name    : Formalism.MainNotions.Gaps.EtaleWeightGaps.hasseRp_smul_Op
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T19:58:32.56883+00:00
-- url     : https://prove2.me/theorems/7d23a007-c2fc-542c-a142-9c15096b1d84
-- title:
--   Etale Weight Gaps: hasse Rp smul Op
-- statement:
--   The Etale Weight Gaps construction uses the hasse Rp smul Op property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L686-L690
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/HasseKpAlgebraMapKl.lean#L686-L690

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

theorem Formalism.MainNotions.Gaps.EtaleWeightGaps.hasseRp_smul_Op (β : Idx D j N →₀ ℕ) (a : Op X la N) (x : Rp X la N) : hasseRp X la N β (a • x) =
    ∑ q ∈ antidiagonal β, hasseOp X la N q.1 a • hasseRp X la N q.2 x := by sorry
