-- Prove2me | Theorems.hex_b9.hex_d1.Thm_LateralTheory_E_CompPf_of_alg
-- name    : LateralTheory.E.CompPf.of_alg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:42:02.537178+00:00
-- url     : https://prove2.me/theorems/b9d19334-3b1f-5aa9-b8bf-c9e142134799
-- title:
--   Comp Pf: of alg
-- statement:
--   The Comp Pf construction uses the of alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CompPf.lean#L27-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CompPf.lean#L27-L40

import Definitions.hex_8c.hex_73.Def_Development_EtaleCohomology_EtaleSheaves_AlgResPropsPf
import Definitions.hex_98.hex_2a.Def_Development_EtaleCohomology_EtaleSheaves_CompPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits Polynomial
open LateralTheory LateralTheory.E LateralTheory.E.CompPf
open LateralTheory.E.t_E3Cut
variable {R D : Type} [CommRing R] [CommRing D] (h : R →+* D)

theorem LateralTheory.E.CompPf.of_alg (x : D) :
    letI : Algebra h.range D := h.range.subtype.toAlgebra
    IsAlgebraic h.range x → ∃ p : R[X], (∃ n, h (p.coeff n) ≠ 0) ∧ p.eval₂ h x = 0 := by sorry
