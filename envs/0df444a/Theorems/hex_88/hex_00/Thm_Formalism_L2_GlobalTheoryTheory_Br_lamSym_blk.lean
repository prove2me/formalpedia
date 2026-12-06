-- Prove2me | Theorems.hex_88.hex_00.Thm_Formalism_L2_GlobalTheoryTheory_Br_lamSym_blk
-- name    : Formalism.L2.GlobalTheoryTheory.Br.lamSym_blk
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:57:55.147185+00:00
-- url     : https://prove2.me/theorems/8800b56c-1aed-58ce-958a-d4e4565f63ab
-- title:
--   Br: lam Sym blk
-- statement:
--   The Br construction uses the lam Sym blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/FormsExtendHolds.lean#L138-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/FormsExtendHolds.lean#L138-L168

import Definitions.hex_70.hex_16.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_StabFunGen
import Definitions.hex_07.hex_2a.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_FormsExtendHolds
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
open Formalism.BasicNotions Formalism.L2.Forms NumberField IsDedekindDomain Matrix Formalism.UG
open scoped TensorProduct
variable {K : Type} {n : ℕ}

theorem Formalism.L2.GlobalTheoryTheory.Br.lamSym_blk [Field K] {N : ℕ} (hN : n + 1 = N) (ψ : AddChar K ℂ) (χ : ℕ → MulChar K ℂ) (k rS t nb : ℕ)
    (hb : rSym k rS + nb * t ≤ n) (M : Matrix (Fin n) (Fin n) K) :
    lamSym ψ χ k rS t nb (blkDg hN M) = lamSym ψ χ k rS t nb M := by sorry
