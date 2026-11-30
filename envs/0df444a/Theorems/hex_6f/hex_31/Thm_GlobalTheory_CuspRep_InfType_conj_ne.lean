-- Prove2me | Theorems.hex_6f.hex_31.Thm_GlobalTheory_CuspRep_InfType_conj_ne
-- name    : GlobalTheory.CuspRep.InfType.conj_ne
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:07:14.546123+00:00
-- url     : https://prove2.me/theorems/6f3106fb-cdaa-574d-9a04-f0e212559b85
-- title:
--   Inf Type: conj ne
-- statement:
--   The Inf Type construction uses the conj ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeCharExponentOfInfinityType.lean#L65-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HeckeCharExponentOfInfinityType.lean#L65-L67

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_92.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharExponentOfInfinityType
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.L2.Host GlobalTheory.CuspRep
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.InfType
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]
omit [NumberField E]

theorem GlobalTheory.CuspRep.InfType.conj_ne (τ : E →+* ℂ) : ComplexEmbedding.conjugate τ ≠ τ := by sorry
