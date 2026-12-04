-- Prove2me | Theorems.hex_be.hex_db.Thm_GlobalTheory_T_exists_tiltIntegersCpEquiv_compatible_untilt
-- name    : GlobalTheory.T.exists_tiltIntegersCpEquiv_compatible_untilt
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T09:40:19.489106+00:00
-- url     : https://prove2.me/theorems/bedb569e-79c3-5c5a-b926-4556f737b006
-- title:
--   T: exists tilt Integers Cp Equiv compatible untilt
-- statement:
--   The T construction uses the exists tilt Integers Cp Equiv compatible untilt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiltIntegersCpEquivCompatibleUntiltStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ExistsTiltIntegersCpEquivCompatibleUntiltStatement.lean#L8-L9

import Mathlib
import Definitions.hex_a5.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiltIntegersCpEquivCompatibleUntilt
import Definitions.hex_db.hex_37.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ImportsAlt
import Definitions.hex_cd.hex_07.Def_GroundTheory_PAdicHodge_TiltValuation
import Definitions.hex_ab.hex_92.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsTiltIntegersCpEquivCompatibleUntiltStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.Per GlobalTheory.PSer
open scoped Formalism.Per
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_tiltIntegersCpEquiv_compatible_untilt : ∀ (l : ℕ) [Fact l.Prime], ∃ e : Fl l ≃+* PreTilt (GroundTheory.PAdicHodge.normInteger ℂ_[l]) l, ∀ x : Fl l, ((PreTilt.untilt (e x) : GroundTheory.PAdicHodge.normInteger ℂ_[l]) : ℂ_[l]) = sh x := by sorry
