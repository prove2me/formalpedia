-- Prove2me | Theorems.hex_84.hex_20.Thm_GlobalTheory_PMon_Ram_ordIs_padic_self
-- name    : GlobalTheory.PMon.Ram.ordIs_padic_self
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T06:36:55.60703+00:00
-- url     : https://prove2.me/theorems/84206112-9a8e-5d84-9344-94b23000d65d
-- title:
--   Ram: ord Is padic self
-- statement:
--   The Ram construction uses the ord Is padic self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OrdIsEqCardInertia.lean#L9-L12
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/OrdIsEqCardInertia.lean#L9-L12

import Mathlib
import Definitions.hex_59.hex_5d.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NoTowerQ
import Definitions.hex_65.hex_26.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NormalizedValuationOfPrimeOfGaloisExtensionStatement
import Definitions.hex_59.hex_3e.Def_GroundTheory_LocalFields_KroneckerWeber
import Definitions.hex_09.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_OrdIsEqCardInertia
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.Loc ValuativeRel GroundTheory.LocalField GlobalTheory.PMon.Ram
open GlobalTheory GlobalTheory.PMon GlobalTheory.PMon.Ram

theorem GlobalTheory.PMon.Ram.ordIs_padic_self (l : ℕ) [Fact l.Prime] : OrdIs ℚ_[l] l 1 := by sorry
