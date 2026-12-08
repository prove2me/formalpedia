-- Prove2me | Theorems.hex_9e.hex_df.Thm_Formalism_L2_Col_sl_blk_det
-- name    : Formalism.L2.Col.sl_blk_det
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T03:19:11.161877+00:00
-- url     : https://prove2.me/theorems/9edfd5e1-5bba-57d5-9453-af3380eb7fd0
-- title:
--   Col: sl blk det
-- statement:
--   The Col construction uses the sl blk det property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L433-L437
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/ColumnsProofs/SymLevEnt.lean#L433-L437

import Mathlib
import Definitions.hex_d0.hex_25.Def_Formalism_LocalToGlobal_Columns_OcbLevIsSym
import Definitions.hex_ab.hex_e3.Def_Formalism_LocalToGlobal_Columns_RecLevelSymF
import Definitions.hex_c9.hex_43.Def_Formalism_LocalToGlobal_Columns_ColumnsProofs_SymLevEnt
import Theorems.hex_f3.hex_76.Thm_Formalism_FG_FormalGroupCoefficients_hs
import Theorems.hex_75.hex_55.Thm_Formalism_L2_Th1_B_Ph_hs

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV
variable {κ K : Type} [CommRing κ] [Field K]

theorem Formalism.L2.Col.sl_blk_det {n r t j s : ℕ} (ht : 0 < t) (hn : n = r + j * t) (hs : s < j) (A : Matrix (Fin n) (Fin n) κ) :
    (A.toSquareBlock (fun i => coarse r (List.replicate j t) i.val) (s + 1)).det =
      (Matrix.of fun a b : Fin t => A (blockPositionsEquiv ht hn hs a).1 (blockPositionsEquiv ht hn hs b).1).det := by sorry
