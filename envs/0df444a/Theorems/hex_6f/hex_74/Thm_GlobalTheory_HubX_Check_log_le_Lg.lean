-- Prove2me | Theorems.hex_6f.hex_74.Thm_GlobalTheory_HubX_Check_log_le_Lg
-- name    : GlobalTheory.HubX.Check.log_le_Lg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:39:27.015468+00:00
-- url     : https://prove2.me/theorems/6f7462fd-24c7-5bf1-8207-119734faf5f7
-- title:
--   Check: log le Lg
-- statement:
--   The Check construction uses the log le Lg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TorsionExponentCondition.lean#L16-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/TorsionExponentCondition.lean#L16-L32

import Mathlib
import Definitions.hex_5c.hex_45.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DecompositionInvariantsCondition
import Definitions.hex_19.hex_07.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_TorsionExponentCondition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Module
open Classical
open GlobalTheory GlobalTheory.HubX GlobalTheory.HubX.Check
variable {D : D7}

theorem GlobalTheory.HubX.Check.log_le_Lg (L : SizeData₂ D) (l k : ℕ) (hl : 2 ≤ l) (hk : (k : ℝ) ≤ 8 * L.sc.b) :
    (Nat.log l k : ℝ) ≤ 5 * TwistedPlaces.large₂ L := by sorry
