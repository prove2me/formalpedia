-- Prove2me | Theorems.hex_8a.hex_d4.Thm_Formalism_L2_GlobalTheoryTheory_Br_blkDg_mul
-- name    : Formalism.L2.GlobalTheoryTheory.Br.blkDg_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:53:03.726591+00:00
-- url     : https://prove2.me/theorems/8ad492a2-bffd-571a-a93e-9733bfab0b89
-- title:
--   Br: blk Dg mul
-- statement:
--   The Br construction uses the blk Dg mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/FormsExtendHolds.lean#L33-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/FormsExtendHolds.lean#L33-L38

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

theorem Formalism.L2.GlobalTheoryTheory.Br.blkDg_mul [CommRing K] {N : ℕ} (hN : n + 1 = N) (A B : Matrix (Fin n) (Fin n) K) :
    blkDg hN (A * B) = blkDg hN A * blkDg hN B := by sorry
