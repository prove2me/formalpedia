-- Prove2me | Theorems.hex_cb.hex_e1.Thm_Formalism_L2_SG_RealObj_HermitianBlockSpans_hJ_conj
-- name    : Formalism.L2.SG.RealObj.HermitianBlockSpans.hJ_conj
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T11:27:22.806145+00:00
-- url     : https://prove2.me/theorems/cbe17168-f4c7-5efd-a912-f995c1ae25d0
-- title:
--   Hermitian Block Spans: h J conj
-- statement:
--   The Hermitian Block Spans construction uses the h J conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HermitianBlockSpans.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HermitianBlockSpans.lean#L28-L32

import Mathlib
import Definitions.hex_08.hex_24.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_RealObj
import Definitions.hex_75.hex_31.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_HermitianBlockSpans
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped ComplexConjugate
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.RealObj Formalism.L2.SG.RealObj.HermitianBlockSpans
open Formalism.L2.SG.HidaSetting
variable {n : ℕ} (ε : Fin n → Bool)

theorem Formalism.L2.SG.RealObj.HermitianBlockSpans.hJ_conj (x y : Fin n → ℂ) : hJ ε y x = star (hJ ε x y) := by sorry
