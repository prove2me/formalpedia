-- Prove2me | Theorems.hex_60.hex_37.Thm_Formalism_L2_SG_RealObj_HermitianBlockSpans_st_triv
-- name    : Formalism.L2.SG.RealObj.HermitianBlockSpans.st_triv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:44:39.355176+00:00
-- url     : https://prove2.me/theorems/6037cc9c-39d9-5f1f-9a78-f7ea9d2db834
-- title:
--   Hermitian Block Spans: st triv
-- statement:
--   The Hermitian Block Spans construction uses the st triv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HermitianBlockSpans.lean#L88-L168
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/HermitianBlockSpans.lean#L88-L168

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

theorem Formalism.L2.SG.RealObj.HermitianBlockSpans.st_triv (e e' : Fin r → Fin n → ℂ) (s : Matrix (Fin n) (Fin n) ℂ)
    (hU : ∀ x y, hJ ε (s *ᵥ x) (s *ᵥ y) = hJ ε x y)
    (h1 : ∀ a : Fin r, (s - 1) *ᵥ e a ∈ spanLt e a.1) (h1' : ∀ a : Fin r, (s - 1) *ᵥ e' a ∈ spanLt e' a.1)
    (h2 : ∀ y, (∀ a, hJ ε (e a) y = 0) → (s - 1) *ᵥ y ∈ spanLt e r)
    (hD : ∀ l (hl : l ≤ r), 1 ≤ l →
      (blk ε e e' hl).det ≠ 0) :
    s = 1 := by sorry
