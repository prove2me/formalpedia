-- Prove2me | Theorems.hex_67.hex_f9.Thm_GlobalTheory_TorsionForm_Pullback_dz_real_smul_scalar
-- name    : GlobalTheory.TorsionForm.Pullback.dz_real_smul_scalar
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:46:37.642029+00:00
-- url     : https://prove2.me/theorems/67f969af-5616-4db1-b437-79061be83173
-- title:
--   Pullback: dz real smul scalar
-- statement:
--   The Pullback construction uses the dz real smul scalar property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAddVectorScalar.lean#L89-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DbarAddVectorScalar.lean#L89-L91

import Mathlib
import Definitions.hex_2f.hex_55.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__TranslationInv_27ddeabb7aac02dc
import Definitions.hex_66.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DbarAddVectorScalar
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open Matrix Set Filter Topology
open GlobalTheory.IndefiniteRowSideFullHecke.SiegelReframe
open GlobalTheory GlobalTheory.TorsionForm GlobalTheory.TorsionForm.Pullback
variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℂ E] {g n : ℕ}
variable {m : ℕ}

theorem GlobalTheory.TorsionForm.Pullback.dz_real_smul_scalar (f : Pt E g → ℂ) (P v : Pt E g) (r : ℝ) :
    d10 f P (r • v) = r • d10 f P v := by sorry
