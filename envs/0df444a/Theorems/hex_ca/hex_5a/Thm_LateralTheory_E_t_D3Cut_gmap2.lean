-- Prove2me | Theorems.hex_ca.hex_5a.Thm_LateralTheory_E_t_D3Cut_gmap2
-- name    : LateralTheory.E.t_D3Cut.gmap2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:47:39.712948+00:00
-- url     : https://prove2.me/theorems/ca5a6337-d559-5527-9005-d794f60e6a57
-- title:
--   t D3 Cut: gmap2
-- statement:
--   The t D3 Cut construction uses the gmap2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ValSuccAbove.lean#L94-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/ValSuccAbove.lean#L94-L102

import Definitions.hex_03.hex_f5.Def_Development_EtaleCohomology_EtaleSheaves_EtaleGroupHomologySlantOfDeltaCochain
import Definitions.hex_71.hex_a2.Def_Development_EtaleCohomology_EtaleSheaves_ValSuccAbove
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.t_D3Cut

theorem LateralTheory.E.t_D3Cut.gmap2 {Γ : Type} [Group Γ] {n : ℕ} (g : Fin n → Γ) (a b : Fin (n + 1)) (f : a ⟶ b) (c d : Fin n) (ha : a.val = c.val)
    (hd : d.val = c.val + 1) (hb : b.val = c.val + 2) : (show Γ from (grpSimplex g).map f) = (g c * g d)⁻¹ := by sorry
