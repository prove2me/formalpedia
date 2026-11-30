-- Prove2me | Theorems.hex_55.hex_ed.Thm_V7_Stage3BelowTwoS3F_phaseOneState_succ
-- name    : V7.Stage3BelowTwoS3F.phaseOneState_succ
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-27T15:56:53.640055+00:00
-- url     : https://prove2.me/theorems/55ed25c5-2082-4cf6-93d5-dd91e96f12b9
-- title:
--   Stage3 Below Two S3 F: phase One State succ
-- statement:
--   The Stage3 Below Two S3 F construction uses the phase One State succ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Semantics.lean#L45-L63
-- source:
--   https://github.com/yuningyang19/parameter_free_gradient_p/blob/f71215fa936fe01aff8a765c62b399e131df963b/V7/Proofs/Stage3BelowTwoS3F/Semantics.lean#L45-L63

import Definitions.hex_19.hex_a4.Def_V7_Proofs_Stage3BelowTwoS3F_Shapes
import Definitions.hex_65.hex_f6.Def_V7_Proofs_Stage3BelowTwoS3F_Semantics
set_option autoImplicit true
open V7 V7.Stage3BelowTwoS3F
attribute [local instance] V7.Stage3BelowTwoS3F.semanticsPropDecidable

theorem V7.Stage3BelowTwoS3F.phaseOneState_succ (p eps M D : ℝ) (x0 : Point d)
    (oracle : PairOracle d) (k : ℕ) :
    phaseOneState p eps M D x0 oracle (k + 1) =
      let state := phaseOneState p eps M D x0 oracle k
      let sNext := state.s - increment (horizon p eps M D) k •
        normalizedGradient M D (phaseOneObs p eps M D x0 oracle k)
      let vNext := belowMirrorMap p sNext
      let xNext :=
        (weight (horizon p eps M D) k /
          weight (horizon p eps M D) (k + 1)) • state.x +
        (increment (horizon p eps M D) (k + 1) /
          weight (horizon p eps M D) (k + 1)) • vNext +
        (increment (horizon p eps M D) k /
          weight (horizon p eps M D) (k + 1)) • (vNext - state.v)
      ⟨sNext, vNext, xNext⟩ := by sorry
