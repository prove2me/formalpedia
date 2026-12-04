-- Prove2me | Theorems.hex_63.hex_99.Thm_Formalism_MainNotions_G_ChF_det_mem_unitsOf
-- name    : Formalism.MainNotions.G.ChF.det_mem_unitsOf
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T23:41:50.083215+00:00
-- url     : https://prove2.me/theorems/6399c4ac-354d-5fc6-a3ca-09f2bc9a0b4b
-- title:
--   Ch F: det mem units Of
-- statement:
--   The Ch F construction uses the det mem units Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/HypTwA.lean#L27-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ChartRank/HypTwA.lean#L27-L30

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

theorem Formalism.MainNotions.G.ChF.det_mem_unitsOf {K : Type} [CommRing K] (O : Subring K) {n : ℕ} (g : GL (Fin n) K)
    (h : ∀ a b, (g : Matrix (Fin n) (Fin n) K) a b ∈ O) (h' : ∀ a b, ((g⁻¹ : GL (Fin n) K) : Matrix (Fin n) (Fin n) K) a b ∈ O) :
    Matrix.GeneralLinearGroup.det g ∈ unitsOf O := by sorry
