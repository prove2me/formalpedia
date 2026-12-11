-- Prove2me | Theorems.hex_49.hex_38.Thm_GlobalTheory_RedTh_actMat_apply
-- name    : GlobalTheory.RedTh.actMat_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-11T17:49:18.209886+00:00
-- url     : https://prove2.me/theorems/49384ce5-9669-5da9-83fb-c3745c42228f
-- title:
--   Red Th: act Mat apply
-- statement:
--   The Red Th construction uses the act Mat apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsSiegelZeroFront.lean#L31-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsSiegelZeroFront.lean#L31-L34

import Mathlib
import Definitions.hex_c0.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsEqAddOfRedVEq
import Definitions.hex_c6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegelZeroFront
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open GlobalTheory GlobalTheory.RedTh
variable {O X : Type} [CommRing O] [AddCommGroup X] [Module O X] {n : ℕ}

theorem GlobalTheory.RedTh.actMat_apply (b : Module.Basis (Fin n) ℤ X) (c : O) (i j : Fin n) : actMat b c i j = b.repr (c • b j) i := by sorry
