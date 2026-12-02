-- Prove2me | Theorems.hex_d3.hex_90.Thm_Formalism_IndefR_NX_isAlgWeightF_bc
-- name    : Formalism.IndefR.NX.isAlgWeightF_bc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:28:45.499566+00:00
-- url     : https://prove2.me/theorems/d390a132-a431-57cf-b8d3-eaa93721f8d5
-- title:
--   NX: is Alg Weight F bc
-- statement:
--   The NX construction uses the is Alg Weight F bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/TwistedCharacterValue.lean#L61-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/TwistedCharacterValue.lean#L61-L74

import Definitions.hex_ac.hex_c9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_ImaginaryGeneratorMulDenominator
import Definitions.hex_d3.hex_f9.Def_Formalism_LocalToGlobal_Columns_MemWmPerp
import Definitions.hex_b4.hex_4d.Def_Formalism_LocalToGlobal_Columns_GenericUnipotentCharacter
import Definitions.hex_1e.hex_a9.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_TwistedCharacterValue
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP NumberField IsDedekindDomain
open Formalism.L2 Formalism.L2.NX Formalism.L2.Col
open scoped TensorProduct
open Formalism Formalism.IndefR Formalism.IndefR.NX
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {n : ℕ} {K K' : Type} [Field K] [Field K'] [Algebra K K']

theorem Formalism.IndefR.NX.isAlgWeightF_bc {W₀ : Type} [AddCommGroup W₀] [Module K W₀]
    (ρ₀ : Representation K (GQ L n) W₀) (h : IsAlgWeightF L n K ρ₀) : IsAlgWeightF L n K' (bcRep (K' := K') ρ₀) := by sorry
