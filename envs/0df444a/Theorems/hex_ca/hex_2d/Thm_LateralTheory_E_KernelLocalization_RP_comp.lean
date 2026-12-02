-- Prove2me | Theorems.hex_ca.hex_2d.Thm_LateralTheory_E_KernelLocalization_RP_comp
-- name    : LateralTheory.E.KernelLocalization.RP_comp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T15:56:10.975461+00:00
-- url     : https://prove2.me/theorems/ca2d50eb-027d-549a-805f-68c19f7527bb
-- title:
--   Kernel Localization: RP comp
-- statement:
--   The Kernel Localization construction uses the RP comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PushColim.lean#L23-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/PushColim.lean#L23-L28

import Definitions.hex_51.hex_ab.Def_Development_EtaleCohomology_EtaleSheaves_KernelLocalization_RangeOfBd
import Definitions.hex_36.hex_bc.Def_Development_EtaleCohomology_EtaleSheaves_KillKerPf
import Definitions.hex_ce.hex_c9.Def_Development_EtaleCohomology_EtaleSheaves_PushColim
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E3Cut LateralTheory.E.StalkCut LateralTheory.E.DescLocPf
open LateralTheory.E.LeafGhostCut
open LateralTheory LateralTheory.E LateralTheory.E.KernelLocalization

theorem LateralTheory.E.KernelLocalization.RP_comp (q : ℕ) (i n : ℤ) {D Y E Z E' Z' : CommRingCat.{0}} (φ : D ⟶ Y) (e : D ⟶ E) (u : Y ⟶ Z) (ψ : E ⟶ Z)
    (h : φ ≫ u = e ≫ ψ) (e' : E ⟶ E') (u' : Z ⟶ Z') (ψ' : E' ⟶ Z') (h' : ψ ≫ u' = e' ≫ ψ') (e2 : D ⟶ E') (u2 : Y ⟶ Z')
    (h2 : φ ≫ u2 = e2 ≫ ψ') (he : e ≫ e' = e2) (hu : u ≫ u' = u2) (z : HR q i n φ) :
    RP q i n φ e2 u2 ψ' h2 z = RP q i n ψ e' u' ψ' h' (RP q i n φ e u ψ h z) := by sorry
