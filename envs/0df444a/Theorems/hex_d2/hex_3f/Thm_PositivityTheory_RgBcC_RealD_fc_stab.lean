-- Prove2me | Theorems.hex_d2.hex_3f.Thm_PositivityTheory_RgBcC_RealD_fc_stab
-- name    : PositivityTheory.RgBcC.RealD.fc_stab
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:14:03.890473+00:00
-- url     : https://prove2.me/theorems/d23f54d9-90a2-54f0-9fe9-881767fa9a3f
-- title:
--   Real D: fc stab
-- statement:
--   The Real D construction uses the fc stab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/RealLeviDescent/FirstSubSecondLeviFamily.lean#L129-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/ArchimedeanBaseChange/ArchimedeanBaseChangeProof/RealDescent/RealLeviDescent/FirstSubSecondLeviFamily.lean#L129-L137

import Definitions.hex_bd.hex_22.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_LeviCommutantWordReduction
import Definitions.hex_6e.hex_4a.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_RealDescent_RealLeviDescent_FirstSubSecondLeviFamily
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset
open PositivityTheory PositivityTheory.RgBcC PositivityTheory.RgBcC.RealD
open Formalism.REAL (GlRel)
variable {n : ℕ}
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem PositivityTheory.RgBcC.RealD.fc_stab (hLS : LevStab) {lev : Fin n → ℕ} (hmono : Monotone lev) {E1 E2 : Fin n → Fin n → Module.End ℂ V}
    (hp : IsPairA E1 E2) (p q : Fin n) :
    (∀ x ∈ bdSub lev E1 E2, firstLeviFamily lev E1 E2 p q x ∈ bdSub lev E1 E2) ∧
      ∀ x ∈ bdSub lev E1 E2, secondLeviFamily lev E1 E2 p q x ∈ bdSub lev E1 E2 := by sorry
