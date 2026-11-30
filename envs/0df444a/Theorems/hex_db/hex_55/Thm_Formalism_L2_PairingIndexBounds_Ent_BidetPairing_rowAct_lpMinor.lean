-- Prove2me | Theorems.hex_db.hex_55.Thm_Formalism_L2_PairingIndexBounds_Ent_BidetPairing_rowAct_lpMinor
-- name    : Formalism.L2.PairingIndexBounds.Ent.BidetPairing.rowAct_lpMinor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:22:15.814643+00:00
-- url     : https://prove2.me/theorems/db5506ea-df60-5950-b363-4ebd1c5b3076
-- title:
--   Bidet Pairing: row Act lp Minor
-- statement:
--   The Bidet Pairing construction uses the row Act lp Minor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L142-L149
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/EvalIdFrameRowAct.lean#L142-L149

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

theorem Formalism.L2.PairingIndexBounds.Ent.BidetPairing.rowAct_lpMinor {R : Type*} [CommRing R] {n : ℕ} (g : Matrix (Fin n) (Fin n) R) (s : ℕ) (hs : s ≤ n) :
    rowAct R g (lpMinor R s hs hs) =
      (Matrix.of fun p q : Fin s => ∑ b : Fin n, C (g (Fin.castLE hs p) b) * X (b, Fin.castLE hs q)).det := by sorry
