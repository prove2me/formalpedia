-- Prove2me | Theorems.hex_d1.hex_0e.Thm_Formalism_L2_GlobalTheoryTheory_Br_blkRow_comp
-- name    : Formalism.L2.GlobalTheoryTheory.Br.blkRow_comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T19:17:04.719556+00:00
-- url     : https://prove2.me/theorems/d10e81f8-f8f3-5aed-9547-5770895d4221
-- title:
--   Br: blk Row comp
-- statement:
--   The Br construction uses the blk Row comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NormOneOfPow.lean#L33-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/NormOneOfPow.lean#L33-L42

import Definitions.hex_39.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_BlkFockLe
import Definitions.hex_98.hex_9d.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NfAllSmulReB
import Definitions.hex_fc.hex_6b.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_NormOneOfPow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open MvPolynomial Formalism.BasicNotions Formalism.L2.Forms
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.Br.blkRow_comp (K L : ι → Matrix (Fin n) (Fin n) ℂ) (P : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    blkRow K (blkRow L P) = blkRow (fun τ => L τ * K τ) P := by sorry
