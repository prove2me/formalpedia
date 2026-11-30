-- Prove2me | Theorems.hex_5a.hex_c3.Thm_GlobalTheory_ProjBlowup_effCartier_of_proportional
-- name    : GlobalTheory.ProjBlowup.effCartier_of_proportional
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:16:59.476905+00:00
-- url     : https://prove2.me/theorems/5ac3a46d-95fd-4080-8fac-777a42a40591
-- title:
--   Proj Blowup: eff Cartier of proportional
-- statement:
--   The Proj Blowup construction uses the eff Cartier of proportional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EffCartierOfProportionalSections.lean#L27-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EffCartierOfProportionalSections.lean#L27-L44

import Mathlib
import Definitions.hex_25.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeneratesAlong
import Definitions.hex_60.hex_58.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EffCartierOfProportionalSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R GlobalTheory.ProjBlowup
open GlobalTheory GlobalTheory.ProjBlowup

theorem GlobalTheory.ProjBlowup.effCartier_of_proportional (R : Type) [CommRing R] (X W T : Scheme.{0}) (I : W.IdealSheafData) (L : LB X)
    (m : ℕ) (σ : Fin (m + 1) → L.Sec) (g : W ⟶ X) (ψ : W ⟶ PSpace R m) (d : T ⟶ W)
    (hI : GeneratesAlong I σ g) (hp : Proportional σ g ψ) (h₁ : IsSchemeTheoreticallyDominant d)
    (h₂ : QuasiCompact d) (hd : ∀ t : T, d t ∉ I.support) : FinalTheorems.EffCartier I := by sorry
