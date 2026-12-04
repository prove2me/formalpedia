-- Prove2me | Theorems.hex_c2.hex_d6.Thm_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_exists_pos
-- name    : Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.exists_pos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:05:35.674153+00:00
-- url     : https://prove2.me/theorems/c2d6e2f4-2260-5477-bcc1-f2ad557fdfb3
-- title:
--   Nilradical Hermitian Frames: exists pos
-- statement:
--   The Nilradical Hermitian Frames construction uses the exists pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormSqLine.lean#L48-L97
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormSqLine.lean#L48-L97

import Mathlib
import Definitions.hex_0b.hex_e0.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_MPFConjTranspose
import Definitions.hex_93.hex_35.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_NormSqLine
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MeasureTheory Matrix
open scoped ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.InfCut Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames
open Formalism.L2.SG.RealObj Formalism.L2.SG.HidaSetting Formalism.REAL
variable {n r k : ℕ} (ε : Fin n → Bool)

theorem Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.exists_pos {e : Fin r → Fin n → ℂ} {z : Fin n → ℂ} {T : ℝ} (hdim : n = 2 * r + 1 + k) (hk : 1 ≤ k)
    (hsig : (Finset.univ.filter (fun i => ε i = false)).card = r + 1) (hez : ∀ a, hJ ε (e a) z = 0)
    (hzz : hJ ε z z = -(T : ℂ)) (hT : 0 < T) :
    ∃ p, (∀ a, hJ ε (e a) p = 0) ∧ hJ ε z p = 0 ∧ 0 < (hJ ε p p).re := by sorry
