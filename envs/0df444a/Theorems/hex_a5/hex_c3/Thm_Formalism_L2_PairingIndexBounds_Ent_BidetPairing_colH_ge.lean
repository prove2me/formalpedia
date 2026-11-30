-- Prove2me | Theorems.hex_a5.hex_c3.Thm_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_colH_ge
-- name    : Formalism.L2.PairingIndexBounds.Ent.BidetPairing.colH_ge
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T18:27:30.672587+00:00
-- url     : https://prove2.me/theorems/a5c37d93-cd9d-4e33-9f8e-b7a300f7e29f
-- title:
--   Bidet Pairing: col H ge
-- statement:
--   The Bidet Pairing construction uses the col H ge property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L17-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L17-L25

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

theorem Formalism.L2.PairingIndexBounds.Ent.BidetPairing.colH_ge (hν : Antitone ν) {k : ℕ} (t : Fin n) (h : k < ν t) : t.val + 1 ≤ colH ν k := by sorry
