-- Prove2me | Theorems.hex_5a.hex_7a.Thm_GlobalTheory_CompanLoc_hform_add_left
-- name    : GlobalTheory.CompanLoc.hform_add_left
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T06:44:36.760346+00:00
-- url     : https://prove2.me/theorems/5a7a9922-c824-5d82-a65d-1167f19e8bee
-- title:
--   Compan Loc: hform add left
-- statement:
--   The Compan Loc construction uses the hform add left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalizationUnimodularCompanionEq.lean#L66-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/LocalizationUnimodularCompanionEq.lean#L66-L74

import Mathlib
import Definitions.hex_64.hex_58.Def_Formalism_LocalToGlobal_PairingIndexBounds_OrthogonalChartLevels_IsOrthCo
import Definitions.hex_d0.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LocalizationUnimodularCompanionEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Formalism.L2.PairingIndexBounds.F
noncomputable section
open GlobalTheory GlobalTheory.CompanLoc
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem GlobalTheory.CompanLoc.hform_add_left {N : ℕ} (σ : E →+* E) (J : Matrix (Fin N) (Fin N) E) (x x' y : Fin N → E) :
    Formalism.UG.hform σ J (x + x') y = Formalism.UG.hform σ J x y + Formalism.UG.hform σ J x' y := by sorry
