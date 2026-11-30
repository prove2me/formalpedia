-- Prove2me | Theorems.hex_4b.hex_1c.Thm_Formalism_L2_PairingIndexBounds_Ent_colH_ge_iff
-- name    : Formalism.L2.PairingIndexBounds.Ent.colH_ge_iff
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T15:22:27.075368+00:00
-- url     : https://prove2.me/theorems/4b1c97da-a628-5e09-ac54-6ef4f1f411ac
-- title:
--   Ent: col H ge iff
-- statement:
--   The Ent construction uses the col H ge iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L269-L295
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/RowActionCoefficients/AdmissibleInterpolation/WeylComplementDetCoeffSpan.lean#L269-L295

import Definitions.hex_24.hex_2e.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_WeylComplementInDetCoeffSpan
import Definitions.hex_3a.hex_e8.Def_Formalism_LocalToGlobal_PairingIndexBounds_RowActionCoefficients_AdmissibleInterpolation_WeylComplementDetCoeffSpan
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

theorem Formalism.L2.PairingIndexBounds.Ent.colH_ge_iff {n : ℕ} (ν : Fin n → ℕ) (hν : Antitone ν) (k : ℕ) (s : Fin n) :
    s.val + 1 ≤ colH ν k ↔ k < ν s := by sorry
