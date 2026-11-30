-- Prove2me | Theorems.hex_72.hex_08.Thm_LateralTheory_E_L_prim_locPf_c1
-- name    : LateralTheory.E.L_prim_locPf.c1
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T20:01:08.692695+00:00
-- url     : https://prove2.me/theorems/7208ce28-f043-5ba6-b7be-7ac687f65925
-- title:
--   L prim loc Pf: c1
-- statement:
--   The L prim loc Pf construction uses the c1 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LPrimLocPf.lean#L180-L193
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LPrimLocPf.lean#L180-L193

import Definitions.hex_25.hex_76.Def_Development_EtaleCohomology_EtaleSheaves_LeafKumSpecPfEv
import Definitions.hex_25.hex_80.Def_Development_EtaleCohomology_EtaleSheaves_LPrimLocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.L_prim_locPf

theorem LateralTheory.E.L_prim_locPf.c1 (hE : EtRoot) (q : ℕ) [NeZero q] (U : Scheme.{0}) (hq : IsUnit (q : Γ(U, ⊤))) :
    Loc U fun V _ => Nonempty (Prim q Γ(V, ⊤)) := by sorry
