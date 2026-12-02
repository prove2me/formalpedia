-- Prove2me | Theorems.hex_a7.hex_64.Thm_LateralTheory_E_CompPf_alg_of
-- name    : LateralTheory.E.CompPf.alg_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:42:02.359766+00:00
-- url     : https://prove2.me/theorems/a764d9aa-74cf-5527-9263-7307d4ea1dac
-- title:
--   Comp Pf: alg of
-- statement:
--   The Comp Pf construction uses the alg of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CompPf.lean#L16-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CompPf.lean#L16-L25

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

theorem LateralTheory.E.CompPf.alg_of (x : D) (p : R[X]) (n : ℕ) (hn : h (p.coeff n) ≠ 0) (hp : p.eval₂ h x = 0) :
    letI : Algebra h.range D := h.range.subtype.toAlgebra
    IsAlgebraic h.range x := by sorry
