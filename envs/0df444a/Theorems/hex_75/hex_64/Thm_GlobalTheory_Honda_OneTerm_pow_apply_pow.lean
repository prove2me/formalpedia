-- Prove2me | Theorems.hex_75.hex_64.Thm_GlobalTheory_Honda_OneTerm_pow_apply_pow
-- name    : GlobalTheory.Honda.OneTerm.pow_apply_pow
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T08:44:10.138698+00:00
-- url     : https://prove2.me/theorems/75642c1f-7884-4a34-a5a4-94b71534ee74
-- title:
--   One Term: pow apply pow
-- statement:
--   The One Term construction uses the pow apply pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HondaTypeReductionToOneTerm.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/HondaTypeReductionToOneTerm.lean#L17-L18

import Mathlib
import Definitions.hex_71.hex_f8.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_EndOmega
import Definitions.hex_47.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_NormSubLeMaxOfUltrametricField
import Definitions.hex_0c.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_HondaTypeReductionToOneTerm
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries GlobalTheory.Honda
open GlobalTheory GlobalTheory.Honda GlobalTheory.Honda.OneTerm
variable {K : Type} [NormedField K]

theorem GlobalTheory.Honda.OneTerm.pow_apply_pow (τ : K →+* K) (i k : ℕ) (x : K) : (τ ^ i) ((τ ^ k) x) = (τ ^ (i + k)) x := by sorry
