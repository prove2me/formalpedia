-- Prove2me | Theorems.hex_bf.hex_8c.Thm_GlobalTheory_EigGlue_inclC_tmul
-- name    : GlobalTheory.EigGlue.inclC_tmul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-05T20:21:33.845073+00:00
-- url     : https://prove2.me/theorems/bf8c8cb8-b95c-5c82-8b3e-ce91c16756c8
-- title:
--   Eig Glue: incl C tmul
-- statement:
--   The Eig Glue construction uses the incl C tmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicPointTraceDual.lean#L44-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PAdicPointTraceDual.lean#L44-L45

import Mathlib
import Definitions.hex_77.hex_ff.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HodgeTateLatticePointFinrankTateModule
import Definitions.hex_27.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PAdicPointTraceDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.HTLat GlobalTheory.EigenSplit Classical
open scoped TensorProduct NNReal
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EigGlue
variable {p : ℕ} [Fact p.Prime] (C : Type) [Field C] [Algebra ℤ_[p] C] {E : Type} [Field E]
  {T : Type} [AddCommGroup T] [Module ℤ_[p] T] (ρ : 𝓞 E →+* Module.End ℤ_[p] T)

theorem GlobalTheory.EigGlue.inclC_tmul (r : ℤ_[p]) (a : 𝓞 E) : inclC C (r ⊗ₜ a) = algebraMap ℤ_[p] C r ⊗ₜ a := by sorry
