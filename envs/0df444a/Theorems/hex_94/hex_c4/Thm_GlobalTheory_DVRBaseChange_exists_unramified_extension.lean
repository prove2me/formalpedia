-- Prove2me | Theorems.hex_94.hex_c4.Thm_GlobalTheory_DVRBaseChange_exists_unramified_extension
-- name    : GlobalTheory.DVRBaseChange.exists_unramified_extension
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-24T12:35:41.554794+00:00
-- url     : https://prove2.me/theorems/94c42e1e-d63c-491f-a4d1-508cff9200c2
-- title:
--   DVRBase Change: exists unramified extension
-- statement:
--   The DVRBase Change construction uses the exists unramified extension property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsUnramifiedExtension.lean#L97-L151
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GenericRegularity/ExistsUnramifiedExtension.lean#L97-L151

import Mathlib
import Definitions.hex_09.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_EqZeroOfForallLTensorEqZero
import Definitions.hex_1e.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_GenericRegularity_ExistsUnramifiedExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open TensorProduct
open GlobalTheory GlobalTheory.DVRBaseChange

theorem GlobalTheory.DVRBaseChange.exists_unramified_extension :
    ∀ (K F T : Type) [Field K] [CharZero K] [Field F] [Algebra K F] [CommRing T] [IsDomain T] [IsDiscreteValuationRing T] [Algebra K T], ∃ (V : Type) (_ : CommRing V) (_ : IsDomain V) (_ : IsDiscreteValuationRing V) (i : T →+* V) (χ : F →+* V), Function.Injective i ∧ (∀ ϖ : T, Irreducible ϖ → Irreducible (i ϖ)) ∧ IsLocalHom i ∧ ∀ a : K, i (algebraMap K T a) = χ (algebraMap K F a) := by sorry
