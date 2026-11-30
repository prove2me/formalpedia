-- Prove2me | Theorems.hex_cf.hex_79.Thm_LateralTheory_CohomologicalPurity_Cl_le_map_of
-- name    : LateralTheory.CohomologicalPurity.Cl.le_map_of
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:38:34.947714+00:00
-- url     : https://prove2.me/theorems/cf797566-ffd3-5511-8ab9-1e1d111d1bd8
-- title:
--   Cl: le map of
-- statement:
--   The Cl construction uses the le map of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafCmpPfId.lean#L8-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/CohomologicalPurity/LeafCmpPfId.lean#L8-L34

import Definitions.hex_a5.hex_b6.Def_Development_EtaleCohomology_CohomologicalPurity_LeafCmpPf
import Definitions.hex_70.hex_24.Def_Development_EtaleCohomology_CohomologicalPurity_LeafCmpPfId
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry
open LateralTheory LateralTheory.CohomologicalPurity LateralTheory.CohomologicalPurity.Cl

theorem LateralTheory.CohomologicalPurity.Cl.le_map_of {d : ℕ} {P : SP d} (F F₀ : Frame P) (C : Type) [CommRing C] (φ : F.B →+* C) (ψ : F₀.B →+* C)
    (e : Spec.map (CommRingCat.ofHom φ) ≫ F.w = Spec.map (CommRingCat.ofHom ψ) ≫ F₀.w) : F.I.map φ ≤ F₀.I.map ψ := by sorry
