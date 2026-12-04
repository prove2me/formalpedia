-- Prove2me | Theorems.hex_4f.hex_81.Thm_Formalism_L2_Col_framePos_of_lt_dim
-- name    : Formalism.L2.Col.framePos_of_lt_dim
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T00:40:54.734776+00:00
-- url     : https://prove2.me/theorems/4f81bb23-76a3-5703-b56c-fde41549dd6e
-- title:
--   Col: frame Pos of lt dim
-- statement:
--   The Col construction uses the frame Pos of lt dim property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ReducedMatrixExtensionEntry.lean#L13-L17
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ReducedMatrixExtensionEntry.lean#L13-L17

import Definitions.hex_3b.hex_d1.Def_Formalism_LocalToGlobal_Columns_StdBasisFlagSubmoduleOfBlockTriangular
import Definitions.hex_11.hex_ff.Def_Formalism_LocalToGlobal_Columns_ReducedMatrixExtensionEntry
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV

theorem Formalism.L2.Col.framePos_of_lt_dim {k₀ c n p : ℕ} (hp : p < n) : LocE.fPos k₀ c n p = if p < k₀ then p else p + c := by sorry
