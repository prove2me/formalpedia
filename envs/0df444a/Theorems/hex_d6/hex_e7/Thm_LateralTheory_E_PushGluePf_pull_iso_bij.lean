-- Prove2me | Theorems.hex_d6.hex_e7.Thm_LateralTheory_E_PushGluePf_pull_iso_bij
-- name    : LateralTheory.E.PushGluePf.pull_iso_bij
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T16:15:54.723174+00:00
-- url     : https://prove2.me/theorems/d6e7c59e-7249-5141-ba5e-56eb3fbd09d4
-- title:
--   Push Glue Pf: pull iso bij
-- statement:
--   The Push Glue Pf construction uses the pull iso bij property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PushGluePf.lean#L20-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PushGluePf.lean#L20-L26

import Definitions.hex_2c.hex_04.Def_Development_EtaleCohomology_EtaleSheaves_CokernelKilling_KillCokOf
import Definitions.hex_c5.hex_22.Def_Development_EtaleCohomology_EtaleSheaves_PushGluePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.KillCokPf.Asm
open scoped TensorProduct
open LateralTheory LateralTheory.E LateralTheory.E.PushGluePf

theorem LateralTheory.E.PushGluePf.pull_iso_bij (R : Type) [CommRing R] (F : Shv R) (n : ℤ) {E E' : Spc} (g : E ⟶ E') [IsIso g] :
    Function.Bijective (pull R g F n) := by sorry
