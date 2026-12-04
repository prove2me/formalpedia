-- Prove2me | Theorems.hex_ac.hex_28.Thm_GlobalTheory_UnrEuler_conjI_ne_zero
-- name    : GlobalTheory.UnrEuler.conjI_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T10:22:16.688492+00:00
-- url     : https://prove2.me/theorems/ac285822-0834-5672-a7ac-17a050c6c703
-- title:
--   Unr Euler: conj I ne zero
-- statement:
--   The Unr Euler construction uses the conj I ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocCharEqValZpow.lean#L77-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocCharEqValZpow.lean#L77-L83

import Mathlib
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_05.hex_20.Def_Development_AbelianVarietyTheory_BlockTheory_DivisorBase_WeilTensorModels
import Definitions.hex_41.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocCharEqValZpow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.UnrEuler
open NumberField IsDedekindDomain GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels
open scoped nonZeroDivisors
open Formalism.L2.Host (aboveF)
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.UnrEuler.conjI_ne_zero (σ : E →ₐ[F] E) {𝔠 : FractionalIdeal (𝓞 E)⁰ E} (h : 𝔠 ≠ 0) : conjI σ 𝔠 ≠ 0 := by sorry
