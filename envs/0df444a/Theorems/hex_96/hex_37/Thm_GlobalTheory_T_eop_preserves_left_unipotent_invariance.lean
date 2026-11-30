-- Prove2me | Theorems.hex_96.hex_37.Thm_GlobalTheory_T_eop_preserves_left_unipotent_invariance
-- name    : GlobalTheory.T.eop_preserves_left_unipotent_invariance
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T08:06:31.454132+00:00
-- url     : https://prove2.me/theorems/9637196f-0edc-5432-af18-e8cbedb6c620
-- title:
--   T: eop preserves left unipotent invariance
-- statement:
--   The T construction uses the eop preserves left unipotent invariance property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EopPreservesLeftUnipotentInvarianceStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EopPreservesLeftUnipotentInvarianceStatement.lean#L7-L8

import Mathlib
import Definitions.hex_8c.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EopPreservesLeftUnipotentInvariance
import Mathlib
import Definitions.hex_c4.hex_bf.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CentralNilGL
import Definitions.hex_39.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EopPreservesLeftUnipotentInvarianceStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory GlobalTheory.CuspRep
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.eop_preserves_left_unipotent_invariance : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a r : ℕ) (f : Sm E a), (∀ (x : BlockIx a r → Ad E) (g : GA E a), f.1 (unip x * g) = f.1 g) → ∀ (τ : E →+* ℂ) (i j : Fin a) (x : BlockIx a r → Ad E) (g : GA E a), (Eop τ i j f).1 (unip x * g) = (Eop τ i j f).1 g := by sorry
