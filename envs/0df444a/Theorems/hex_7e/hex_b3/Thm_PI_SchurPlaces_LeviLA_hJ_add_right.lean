-- Prove2me | Theorems.hex_7e.hex_b3.Thm_PI_SchurPlaces_LeviLA_hJ_add_right
-- name    : PI.SchurPlaces.LeviLA.hJ_add_right
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T07:57:22.561065+00:00
-- url     : https://prove2.me/theorems/7eb3521d-74c5-436f-8a2f-df475f17a328
-- title:
--   Levi LA: h J add right
-- statement:
--   The Levi LA construction uses the h J add right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HermitianCombinationZ.lean#L15-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HermitianCombinationZ.lean#L15-L16

import Mathlib
import Definitions.hex_74.hex_1b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_UnitaryHaarProducts_InHHDef
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_HermitianCombinationZ
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Finset
open scoped ComplexConjugate
open PI PI.SchurPlaces PI.SchurPlaces.LeviLA
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)

theorem PI.SchurPlaces.LeviLA.hJ_add_right (x y y' : Fin n → ℂ) : hJ ε x (y + y') = hJ ε x y + hJ ε x y' := by sorry
