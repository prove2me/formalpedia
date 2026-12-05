-- Prove2me | Theorems.hex_5a.hex_80.Thm_GlobalTheory_SemiTwist_cocR_add_left
-- name    : GlobalTheory.SemiTwist.cocR_add_left
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T10:54:38.728217+00:00
-- url     : https://prove2.me/theorems/5a80bd27-52e1-522b-b723-437d110b1517
-- title:
--   Semi Twist: coc R add left
-- statement:
--   The Semi Twist construction uses the coc R add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CocRZeroLeft.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/CocRZeroLeft.lean#L17-L19

import Mathlib
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_00.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ThCLeftStab
import Definitions.hex_5c.hex_24.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_CocRZeroLeft
import Theorems.hex_80.hex_2c.Thm_Formalism_FrobeniusOrbits_Cond_emb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.L2.Ker
noncomputable section
open GlobalTheory GlobalTheory.SemiTwist
variable {E : Type} [Field E] [NumberField E] [StarRing E] {ι : Type} [Fintype ι] {a b : ℕ}
  (emb : ι → E →+* ℂ) (δ : ℂ) (d : ℕ) (sc : ℝ)

theorem GlobalTheory.SemiTwist.cocR_add_left (x y z : Formalism.L2.Col.HomE E a b) :
    cocR emb δ d sc (x + y) z = cocR (ι := ι) emb δ d sc x z + cocR emb δ d sc y z := by sorry
