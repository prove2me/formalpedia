-- Prove2me | Theorems.hex_cf.hex_6a.Thm_GlobalTheory_WittSignature_wittIdx_le_signature
-- name    : GlobalTheory.WittSignature.wittIdx_le_signature
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T14:46:26.993361+00:00
-- url     : https://prove2.me/theorems/cf6abd3a-ddce-5269-bddc-1d341959a32e
-- title:
--   Witt Signature: witt Idx le signature
-- statement:
--   The Witt Signature construction uses the witt Idx le signature property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeOfIsotropicSignature.lean#L72-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LeOfIsotropicSignature.lean#L72-L108

import Mathlib
import Definitions.hex_31.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SiegelWeilAnisotropic
import Definitions.hex_20.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LeOfIsotropicSignature
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.SchurIrreducible NumberField IsDedekindDomain MeasureTheory Filter Topology GlobalTheory.ThetaInner
open scoped InnerProductSpace
open Matrix
open GlobalTheory GlobalTheory.WittSignature

theorem GlobalTheory.WittSignature.wittIdx_le_signature : ∀ (E : Type) [Field E] [NumberField E] [StarRing E] (S : Formalism.BasicNotions.HSpace E), S.SigOK → ∀ τ : E →+* ℂ, (∀ a : E, τ (star a) = starRingEnd ℂ (τ a)) → wittIdx S ≤ (S.sig τ).1 ∧ wittIdx S ≤ (S.sig τ).2 := by sorry
