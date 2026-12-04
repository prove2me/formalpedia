-- Prove2me | Theorems.hex_a9.hex_b5.Thm_GlobalTheory_CharPair_GradR_homogeneousComponent_embR_mem
-- name    : GlobalTheory.CharPair.GradR.homogeneousComponent_embR_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:01:47.289922+00:00
-- url     : https://prove2.me/theorems/a9b54ddc-b653-5e88-91f8-df82c9b4555c
-- title:
--   Grad R: homogeneous Component emb R mem
-- statement:
--   The Grad R construction uses the homogeneous Component emb R mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomogeneousComponentInRangeEmbedding.lean#L28-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HomogeneousComponentInRangeEmbedding.lean#L28-L35

import Mathlib
import Definitions.hex_f7.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetSNeZero
import Definitions.hex_36.hex_b7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HomogeneousComponentInRangeEmbedding
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial Formalism.BasicNotions.TH GlobalTheory.CharPair
open GlobalTheory GlobalTheory.CharPair GlobalTheory.CharPair.GradR

theorem GlobalTheory.CharPair.GradR.homogeneousComponent_embR_mem (P Q R : ℕ) (h : P ≤ R) (k : ℕ) (G : Mdl P Q) (n : ℕ) :
    homogeneousComponent n (embR P Q R h k G) ∈ LinearMap.range (embR P Q R h k) := by sorry
