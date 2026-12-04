-- Prove2me | Theorems.hex_cf.hex_ad.Thm_Formalism_L2_SG_RealObj_HermitianBlockSpans_zero_of_perp_right
-- name    : Formalism.L2.SG.RealObj.HermitianBlockSpans.zero_of_perp_right
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T11:42:13.589365+00:00
-- url     : https://prove2.me/theorems/cfad2ec8-6320-5fec-9d28-3c7d963efc76
-- title:
--   Hermitian Block Spans: zero of perp right
-- statement:
--   The Hermitian Block Spans construction uses the zero of perp right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HermitianBlockSpans.lean#L57-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HermitianBlockSpans.lean#L57-L72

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
variable {r : ℕ}

theorem Formalism.L2.SG.RealObj.HermitianBlockSpans.zero_of_perp_right (e e' : Fin r → Fin n → ℂ) {a : ℕ} (ha : a ≤ r)
    (hD : a = 0 ∨ (blk ε e e' ha).det ≠ 0)
    {x : Fin n → ℂ} (hx : x ∈ spanLt e' a) (hp : ∀ b : Fin a, hJ ε (e (Fin.castLE ha b)) x = 0) : x = 0 := by sorry
