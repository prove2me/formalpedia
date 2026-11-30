-- Prove2me | Theorems.hex_c1.hex_4f.Thm_GlobalTheory_GenericForm_map_span_genForm
-- name    : GlobalTheory.GenericForm.map_span_genForm
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T10:35:17.041746+00:00
-- url     : https://prove2.me/theorems/c14f0b74-a6cf-4b7c-974c-eebe7de1bcae
-- title:
--   Generic Form: map span gen Form
-- statement:
--   The Generic Form construction uses the map span gen Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericLinearFormPrime.lean#L43-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GenericLinearFormPrime.lean#L43-L45

import Mathlib
import Definitions.hex_c6.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsWeaklyRegularMapCAppendMapLinForm
import Definitions.hex_92.hex_c2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GenericLinearFormPrime
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GenericForm
variable (k A : Type) [Field k] [CommRing A] [IsDomain A] [Algebra k A] (N : ℕ)
variable {k A N}

theorem GlobalTheory.GenericForm.map_span_genForm (a : Fin N → A) :
    (Ideal.span {genForm (k := k) a}).map (polyEquiv k A N) = Ideal.span {linForm a ()} := by sorry
