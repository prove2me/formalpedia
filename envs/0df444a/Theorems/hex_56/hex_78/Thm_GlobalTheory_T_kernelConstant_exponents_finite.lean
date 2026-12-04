-- Prove2me | Theorems.hex_56.hex_78.Thm_GlobalTheory_T_kernelConstant_exponents_finite
-- name    : GlobalTheory.T.kernelConstant_exponents_finite
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:02:11.284657+00:00
-- url     : https://prove2.me/theorems/5678ad28-9196-5967-b105-5fe7c12457d3
-- title:
--   T: kernel Constant exponents finite
-- statement:
--   The T construction uses the kernel Constant exponents finite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelConstantExponentsFiniteStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KernelConstantExponentsFiniteStatement.lean#L7-L8

import Mathlib
import Definitions.hex_88.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelConstantExponentsFinite
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_2b.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KernelConstantExponentsFiniteStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.kernelConstant_exponents_finite : ∀ (D : D7) (γ₀ : IsoK D) (k : KapChoice γ₀), k.YFinite := by sorry
