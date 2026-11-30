-- Prove2me | Theorems.hex_b5.hex_2d.Thm_PI_LevelKSplit_W_SemiG_Dat_pX_apply
-- name    : PI.LevelKSplit.W.SemiG.Dat.pX_apply
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T00:12:26.989686+00:00
-- url     : https://prove2.me/theorems/b52d2ccb-5bb8-4b09-9431-3f8f4eaf35a5
-- title:
--   Dat: p X apply
-- statement:
--   The Dat construction uses the p X apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelSplitting/SemiGen.lean#L111-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/PeriodIntegrals/UnitaryGroupMassFormula/LevelSplitting/SemiGen.lean#L111-L112

import Mathlib
import Definitions.hex_1b.hex_42.Def_Formalism_SatakeDualWeyl_Statement
import Definitions.hex_6c.hex_c0.Def_Formalism_PeriodIntegrals_UnitaryGroupMassFormula_LevelSplitting_SemiGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PI PI.LevelKSplit PI.LevelKSplit.W PI.LevelKSplit.W.SemiG
open Formalism.UG
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n] {r : ℕ}
open PI.LevelKSplit.W.SemiG.Dat
variable (D : Dat A n r)
variable {D}
variable (D)

theorem PI.LevelKSplit.W.SemiG.Dat.pX_apply (v : n → A) : D.pX v = ∑ a, D.h (D.f a) v • D.e a := by sorry
