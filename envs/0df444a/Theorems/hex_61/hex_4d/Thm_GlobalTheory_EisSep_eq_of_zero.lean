-- Prove2me | Theorems.hex_61.hex_4d.Thm_GlobalTheory_EisSep_eq_of_zero
-- name    : GlobalTheory.EisSep.eq_of_zero
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T11:42:47.594637+00:00
-- url     : https://prove2.me/theorems/614da6e0-0f04-5942-8f64-1b60f147bfcc
-- title:
--   Eis Sep: eq of zero
-- statement:
--   The Eis Sep construction uses the eq of zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsEisensteinSlashNeOutsideGamma.lean#L77-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsEisensteinSlashNeOutsideGamma.lean#L77-L83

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

theorem GlobalTheory.EisSep.eq_of_zero {M : ℕ} {c : Fin 2 → ZMod M} {v : Fin 2 → ℤ} (hv : v ∈ gammaSet M 1 c) (h0 : v 0 = 0) :
    v = ![0, 1] ∨ v = ![0, -1] := by sorry
