-- Prove2me | Theorems.hex_b7.hex_12.Thm_Formalism_L2_Forms_eval_blkRow
-- name    : Formalism.L2.Forms.eval_blkRow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T23:14:43.057989+00:00
-- url     : https://prove2.me/theorems/b712e653-b907-5dc6-97cd-6714320ea62e
-- title:
--   Forms: eval blk Row
-- statement:
--   The Forms construction uses the eval blk Row property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrRep.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/TiedBrRep.lean#L17-L23

import Definitions.hex_cd.hex_b7.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrUnit
import Definitions.hex_e0.hex_49.Def_Formalism_LocalToGlobal_GlobalTheory_GL4_BranchingNormalisedOfAdjoint
import Definitions.hex_76.hex_d9.Def_Formalism_LocalToGlobal_HermitianForms_TiedBrRep
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions MvPolynomial
variable {ι : Type} [Fintype ι] {n : ℕ}

theorem Formalism.L2.Forms.eval_blkRow (K : ι → Matrix (Fin n) (Fin n) ℂ) (x : ι × Fin n × Fin n → ℂ) (P : MvPolynomial (ι × Fin n × Fin n) ℂ) :
    eval x (blkRow K P) = eval (fun v => ∑ c : Fin n, K v.1 v.2.1 c * x (v.1, c, v.2.2)) P := by sorry
