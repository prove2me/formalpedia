-- Prove2me | Theorems.hex_73.hex_88.Thm_GlobalTheory_NormSurjMod_normOnto_span_nat
-- name    : GlobalTheory.NormSurjMod.normOnto_span_nat
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T10:51:21.872709+00:00
-- url     : https://prove2.me/theorems/7388e0e9-5f08-4119-8231-ed268a0f1996
-- title:
--   Norm Surj Mod: norm Onto span nat
-- statement:
--   The Norm Surj Mod construction uses the norm Onto span nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormEquationModN.lean#L70-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NormEquationModN.lean#L70-L121

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_4f.hex_55.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormOntoOfLeRadical
import Definitions.hex_41.hex_87.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NormEquationModN
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.NormSurjMod
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.NormSurjMod.normOnto_span_nat (H : Host E) (N : ℕ) (hN : 0 < N) :
    NormOnto (H.bar : 𝓞 E →+* 𝓞 E) (Ideal.span {(N : 𝓞 E)}) := by sorry
