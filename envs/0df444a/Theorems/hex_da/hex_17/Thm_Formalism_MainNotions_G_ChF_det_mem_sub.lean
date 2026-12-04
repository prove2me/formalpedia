-- Prove2me | Theorems.hex_da.hex_17.Thm_Formalism_MainNotions_G_ChF_det_mem_sub
-- name    : Formalism.MainNotions.G.ChF.det_mem_sub
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T21:56:19.608966+00:00
-- url     : https://prove2.me/theorems/da17bced-d888-5d05-b753-53bb0a28f611
-- title:
--   Ch F: det mem sub
-- statement:
--   The Ch F construction uses the det mem sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/HypTwA.lean#L10-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/HypTwA.lean#L10-L15

import Definitions.hex_05.hex_29.Def_Formalism_SharpRestriction_GrowthBounds_IntegralWeylLatticeSpan_SelfDualCongr
import Definitions.hex_1f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_ChartRank_HypTwA
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.G.ChF
open Formalism.BasicNotions Formalism.MainNotions.G Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG Formalism.L2.G.Cmp Formalism.L2.G Formalism.L2.G.RelativeIndexFlags
open scoped TensorProduct

theorem Formalism.MainNotions.G.ChF.det_mem_sub {K : Type} [CommRing K] (O : Subring K) {n : ℕ} (A : Matrix (Fin n) (Fin n) K) (h : ∀ a b, A a b ∈ O) :
    A.det ∈ O := by sorry
