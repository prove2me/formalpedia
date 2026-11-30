-- Prove2me | Theorems.hex_b2.hex_78.Thm_GlobalTheory_ProjBlowup_exists_unit_appLE_sec
-- name    : GlobalTheory.ProjBlowup.exists_unit_appLE_sec
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T11:51:57.509856+00:00
-- url     : https://prove2.me/theorems/b27895e3-85a3-46fe-a5f7-56d1885c282c
-- title:
--   Proj Blowup: exists unit app LE sec
-- statement:
--   The Proj Blowup construction uses the exists unit app LE sec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsProjMapProportionalSections.lean#L15-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsProjMapProportionalSections.lean#L15-L23

import Mathlib
import Definitions.hex_25.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeneratesAlong
import Definitions.hex_9e.hex_46.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_CoeNonzeroLocusCanonicalEqComplRange
import Definitions.hex_af.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsProjMapProportionalSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.ProjSpace GlobalTheory.Cartier
open GlobalTheory GlobalTheory.ProjBlowup
variable {X W : Scheme.{0}} {L : LB X} {m : ℕ}

theorem GlobalTheory.ProjBlowup.exists_unit_appLE_sec (σ : Fin (m + 1) → L.Sec) (g : W ⟶ X) (k l : L.ι) {T : W.Opens}
    (hk : T ≤ g ⁻¹ᵁ L.U k) (hl : T ≤ g ⁻¹ᵁ L.U l) : ∃ u : Γ(W, T)ˣ, ∀ j,
      (g.appLE (L.U k) T hk).hom ((σ j).f k) = u * (g.appLE (L.U l) T hl).hom ((σ j).f l) := by sorry
