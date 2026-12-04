-- Prove2me | Theorems.hex_64.hex_2f.Thm_Formalism_L2_SG_RealObj_HermitianBlockSpans_hJ_sum_right
-- name    : Formalism.L2.SG.RealObj.HermitianBlockSpans.hJ_sum_right
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:44:22.726878+00:00
-- url     : https://prove2.me/theorems/642fe112-11d7-55ae-b62e-ed2011d2f9a7
-- title:
--   Hermitian Block Spans: h J sum right
-- statement:
--   The Hermitian Block Spans construction uses the h J sum right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HermitianBlockSpans.lean#L21-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HermitianBlockSpans.lean#L21-L26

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

theorem Formalism.L2.SG.RealObj.HermitianBlockSpans.hJ_sum_right {m : ℕ} (c : Fin m → ℂ) (v : Fin m → Fin n → ℂ) (w : Fin n → ℂ) :
    hJ ε w (∑ i, c i • v i) = ∑ i, c i * hJ ε w (v i) := by sorry
