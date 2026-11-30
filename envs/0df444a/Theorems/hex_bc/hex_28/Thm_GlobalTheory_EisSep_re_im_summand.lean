-- Prove2me | Theorems.hex_bc.hex_28.Thm_GlobalTheory_EisSep_re_im_summand
-- name    : GlobalTheory.EisSep.re_im_summand
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:42:55.880352+00:00
-- url     : https://prove2.me/theorems/bc28de2d-37a5-4c24-bc56-85fcdcac4801
-- title:
--   Eis Sep: re im summand
-- statement:
--   The Eis Sep construction uses the re im summand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsEisensteinSlashNeOutsideGamma.lean#L19-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsEisensteinSlashNeOutsideGamma.lean#L19-L21

import Mathlib
import Definitions.hex_a4.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteIndexOfGammaLe
import Definitions.hex_3d.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsEisensteinSlashNeOutsideGamma
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open UpperHalfPlane Filter GlobalTheory.OddFrame
open ModularForm (E₄ E₆)
open scoped MatrixGroups ModularForm Manifold Topology
noncomputable section
open GlobalTheory GlobalTheory.EisSep
open EisensteinSeries Complex

theorem GlobalTheory.EisSep.re_im_summand (v : Fin 2 → ℤ) (n : ℕ) :
    ((v 0 : ℂ) * (pt n : ℂ) + v 1).re = v 1 ∧ ((v 0 : ℂ) * (pt n : ℂ) + v 1).im = v 0 * ((n : ℝ) + 1) := by sorry
