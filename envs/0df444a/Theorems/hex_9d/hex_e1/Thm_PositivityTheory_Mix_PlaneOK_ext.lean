-- Prove2me | Theorems.hex_9d.hex_e1.Thm_PositivityTheory_Mix_PlaneOK_ext
-- name    : PositivityTheory.Mix.PlaneOK.ext
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-24T11:45:43.799704+00:00
-- url     : https://prove2.me/theorems/9de15c6c-5aa6-4ed9-b8ae-989dd20b413b
-- title:
--   Plane OK: ext
-- statement:
--   The Plane OK construction uses the ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/PlaneGen.lean#L76-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/LeviDeterminants/MixedModels/PlaneGen.lean#L76-L84

import Mathlib
import Definitions.hex_fd.hex_c3.Def_Development_WeilBound_ThetaLifts_LeviDeterminants_MixedModels_PlaneGen
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Mix
open Matrix
variable {R : Type} [CommRing R] {n k : ℕ}
variable {c : R →+* R} {J : Matrix (Fin n) (Fin n) R}
open PositivityTheory.Mix.PlaneOK
variable {ε : R} {x y : Fin n → R} {ι : Matrix (Fin n) (Fin k) R} (h : PlaneOK c J ε x y ι)
include h

theorem PositivityTheory.Mix.PlaneOK.ext {A B : Matrix (Fin n) (Fin n) R} (hx : A *ᵥ x = B *ᵥ x) (hy : A *ᵥ y = B *ᵥ y)
    (hi : ∀ z, A *ᵥ (ι *ᵥ z) = B *ᵥ (ι *ᵥ z)) : A = B := by sorry
