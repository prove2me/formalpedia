-- Prove2me | Theorems.hex_8d.hex_e9.Thm_LateralTheory_E_CompPf_eval_map_rr
-- name    : LateralTheory.E.CompPf.eval_map_rr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:41:56.994311+00:00
-- url     : https://prove2.me/theorems/8de94fbe-2783-565e-863f-4393680e5f37
-- title:
--   Comp Pf: eval map rr
-- statement:
--   The Comp Pf construction uses the eval map rr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CompPf.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/CompPf.lean#L12-L14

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

theorem LateralTheory.E.CompPf.eval_map_rr (p : R[X]) (x : D) :
    (p.map h.rangeRestrict).eval₂ h.range.subtype x = p.eval₂ h x := by sorry
