-- Prove2me | Theorems.hex_5e.hex_b9.Thm_GlobalTheory_T_localUpperUnipotent_adelic_upperUnipotent
-- name    : GlobalTheory.T.localUpperUnipotent_adelic_upperUnipotent
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T23:52:38.837135+00:00
-- url     : https://prove2.me/theorems/5eb9e14e-84cd-5ea9-a687-2c8820bb05d8
-- title:
--   T: local Upper Unipotent adelic upper Unipotent
-- statement:
--   The T construction uses the local Upper Unipotent adelic upper Unipotent property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalUpperUnipotentAdelicUpperUnipotentStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/LocalUpperUnipotentAdelicUpperUnipotentStatement.lean#L6-L7

import Mathlib
import Definitions.hex_b5.hex_02.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalUpperUnipotentAdelicUpperUnipotent
import Definitions.hex_60.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnipotentBlockColumnIndex
import Definitions.hex_b4.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_LocalUpperUnipotentAdelicUpperUnipotentStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Matrix GlobalTheory.CuspRep GlobalTheory.CuspGeneric
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.localUpperUnipotent_adelic_upperUnipotent : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (w : HeightOneSpectrum (𝓞 E)) (u : GL (Fin a) (w.adicCompletion E)), (∀ i j : Fin a, j < i → u.val i j = 0) → (∀ j : Fin a, u.val j j = 1) → (∀ i j : Fin a, j < i → (finGL E a (locGL E a w u)).val i j = 0) ∧ (∀ j : Fin a, (finGL E a (locGL E a w u)).val j j = 1) ∧ ∑ p : Fin a × Fin a with (p.2 : ℕ) = p.1 + 1, (finGL E a (locGL E a w u)).val p.1 p.2 = sFin E (sLoc E w (∑ p : Fin a × Fin a with (p.2 : ℕ) = p.1 + 1, u.val p.1 p.2)) := by sorry
