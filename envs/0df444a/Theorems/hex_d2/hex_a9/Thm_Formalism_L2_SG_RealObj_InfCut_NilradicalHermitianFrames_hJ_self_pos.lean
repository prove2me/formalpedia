-- Prove2me | Theorems.hex_d2.hex_a9.Thm_Formalism_L2_SG_RealObj_InfCut_NilradicalHermitianFrames_hJ_self_pos
-- name    : Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.hJ_self_pos
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T15:05:35.831547+00:00
-- url     : https://prove2.me/theorems/d2a98518-8d7b-5d55-ae8a-7cd88aa10bb5
-- title:
--   Nilradical Hermitian Frames: h J self pos
-- statement:
--   The Nilradical Hermitian Frames construction uses the h J self pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormSqLine.lean#L28-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/NormSqLine.lean#L28-L46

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

theorem Formalism.L2.SG.RealObj.InfCut.NilradicalHermitianFrames.hJ_self_pos {x : Fin n → ℂ} (hx : ∀ i, ε i = false → x i = 0) (hx0 : x ≠ 0) : 0 < (hJ ε x x).re := by sorry
