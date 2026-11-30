-- Prove2me | Theorems.hex_a0.hex_a2.Thm_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_nuNext_le
-- name    : Formalism.L2.PairingIndexBounds.Ent.BidetPairing.nuNext_le
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T06:37:23.641483+00:00
-- url     : https://prove2.me/theorems/a0a2f45e-1764-5da0-8416-55b7a34e2265
-- title:
--   Bidet Pairing: nu Next le
-- statement:
--   The Bidet Pairing construction uses the nu Next le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L75-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L75-L79

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_36.hex_63.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_EvalIdFrameRowAct
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Ent
open Formalism.GradedWeylDivisibility Formalism.L2.G.Model.TS Formalism.L2.G.Pend
open Formalism.L2.PairingIndexBounds.Ent.BidetPairing
variable {n : ℕ} {ν : Fin n → ℕ}

theorem Formalism.L2.PairingIndexBounds.Ent.BidetPairing.nuNext_le (hν : Antitone ν) (s : Fin n) : nuNext ν s ≤ ν s := by sorry
