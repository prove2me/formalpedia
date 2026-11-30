-- Prove2me | Theorems.hex_70.hex_08.Thm_GlobalTheory_LvT_PtModel_inc_smul
-- name    : GlobalTheory.LvT.PtModel.inc_smul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:50:26.838131+00:00
-- url     : https://prove2.me/theorems/70080b98-2dbe-4d01-88a7-804c14e63b63
-- title:
--   Pt Model: inc smul
-- statement:
--   The Pt Model construction uses the inc smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimeIncidenceFiniteFibresStable.lean#L298-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/LevelPrimeIncidenceFiniteFibresStable.lean#L298-L305

import Mathlib
import Definitions.hex_9e.hex_25.Def_Development_AbelianVarietyTheory_Definitions_GlobalTwisting_FormsStable
import Definitions.hex_6b.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_LevelPrimeIncidenceFiniteFibresStable
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LvT
open Formalism.BasicNotions Classical NumberField

theorem GlobalTheory.LvT.PtModel.inc_smul {D : D7} {u : D.what₂.Word} {X : Ch D u} {i : ℕ} (M : PtModel X i) (v : X.A.vT)
    (g : M.G) (p p₁ : M.Pt) (h : M.Inc v p p₁) : M.Inc v (g • p) (g • p₁) := by sorry
