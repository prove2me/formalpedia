-- Prove2me | Theorems.hex_97.hex_2b.Thm_P2M_PI_SchurPlaces_LeviLA_hJ_sub_left__70436fc14ab2
-- name    : P2M_PI_SchurPlaces_LeviLA_hJ_sub_left__70436fc14ab2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:37:55.608126+00:00
-- url     : https://prove2.me/theorems/972b7d4e-7514-55db-9263-ea75728563b2
-- title:
--   P2 M PI Schur Places Levi LA h J sub left  70436fc14ab2: P2 M PI Schur Places Levi LA h J sub left  70436fc14ab2
-- statement:
--   The P2 M PI Schur Places Levi LA h J sub left  70436fc14ab2 construction uses the P2 M PI Schur Places Levi LA h J sub left  70436fc14ab2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HermitianCombinationZ.lean#L24-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/HermitianCombinationZ.lean#L24-L25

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

theorem P2M_PI_SchurPlaces_LeviLA_hJ_sub_left__70436fc14ab2 (x x' y : Fin n → ℂ) : hJ ε (x - x') y = hJ ε x y - hJ ε x' y := by sorry

alias «PI».«SchurPlaces».«LeviLA».«hJ_sub_left'» := P2M_PI_SchurPlaces_LeviLA_hJ_sub_left__70436fc14ab2
