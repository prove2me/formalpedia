-- Prove2me | Theorems.hex_5f.hex_7f.Thm_P2M_GlobalTheory_CharVal_mem_locP__2902ad707683
-- name    : P2M_GlobalTheory_CharVal_mem_locP__2902ad707683
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:56:35.126148+00:00
-- url     : https://prove2.me/theorems/5f7f278c-650d-5d88-a005-674ce89c8dea
-- title:
--   P2 M Global Theory Char Val mem loc P  2902ad707683: P2 M Global Theory Char Val mem loc P  2902ad707683
-- statement:
--   The P2 M Global Theory Char Val mem loc P  2902ad707683 construction uses the P2 M Global Theory Char Val mem loc P  2902ad707683 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MaxVSpanSingleton.lean#L199-L201
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/MaxVSpanSingleton.lean#L199-L201

import Mathlib
import Definitions.hex_96.hex_26.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_CharacterValuation
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.CharVal
open Formalism.HermitianLatticesTheory Formalism.L2.Col
variable {E : Type} [Field E] [NumberField E]
variable {P : HeightOneSpectrum (𝓞 E)} {I J : Submodule (𝓞 E) E} {γ δ : WithZero (Multiplicative ℤ)}
open NumberField IsDedekindDomain
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E]
variable {P : HeightOneSpectrum (𝓞 E)} {I J : Submodule (𝓞 E) E} {γ δ : WithZero (Multiplicative ℤ)}

theorem P2M_GlobalTheory_CharVal_mem_locP__2902ad707683 (I : Submodule (𝓞 E) E) (x : E) :
    x ∈ _root_.Formalism.HermitianLatticesTheory.localization₂ P.asIdeal I ↔ ∃ s : 𝓞 E, s ∉ P.asIdeal ∧ s • x ∈ I := by sorry

alias «GlobalTheory».«CharVal».«mem_locP'» := P2M_GlobalTheory_CharVal_mem_locP__2902ad707683
