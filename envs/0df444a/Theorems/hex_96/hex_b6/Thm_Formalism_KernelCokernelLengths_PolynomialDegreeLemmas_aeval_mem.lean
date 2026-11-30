-- Prove2me | Theorems.hex_96.hex_b6.Thm_Formalism_KernelCokernelLengths_PolynomialDegreeLemmas_aeval_mem
-- name    : Formalism.KernelCokernelLengths.PolynomialDegreeLemmas.aeval_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T20:09:58.287348+00:00
-- url     : https://prove2.me/theorems/96b6b488-45a8-54ca-8507-95dea245ffba
-- title:
--   Polynomial Degree Lemmas: aeval mem
-- statement:
--   The Polynomial Degree Lemmas construction uses the aeval mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/PdFacts.lean#L17-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/JumpKernelCokernel/JumpShiftProofs/PdFacts.lean#L17-L37

import Definitions.hex_73.hex_38.Def_Formalism_JumpKernelCokernel_Statement
import Definitions.hex_b1.hex_15.Def_Formalism_JumpKernelCokernel_JumpShiftProofs_PdFacts
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.KernelCokernelLengths Formalism.KernelCokernelLengths.PolynomialDegreeLemmas
open Polynomial
variable {O : Type} [CommRing O] {V : Type} [AddCommGroup V] [Module O V]

theorem Formalism.KernelCokernelLengths.PolynomialDegreeLemmas.aeval_mem (d : Module.End O V) (M : Submodule O V) (hM : M.map d ≤ M) :
    ∀ (Q : O[X]) (v : V), v ∈ M → aeval d Q v ∈ M := by sorry
