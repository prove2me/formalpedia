-- Prove2me | Theorems.hex_99.hex_42.Thm_GlobalTheory_ProjBlowup_eq_of_proportional
-- name    : GlobalTheory.ProjBlowup.eq_of_proportional
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T11:25:01.884749+00:00
-- url     : https://prove2.me/theorems/99425b51-b3d1-495e-a450-cb6d972cd69a
-- title:
--   Proj Blowup: eq of proportional
-- statement:
--   The Proj Blowup construction uses the eq of proportional property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfProportionalToGeneratingSections.lean#L22-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EqOfProportionalToGeneratingSections.lean#L22-L39

import Mathlib
import Definitions.hex_25.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeneratesAlong
import Definitions.hex_f4.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EqOfProportionalToGeneratingSections
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits TopologicalSpace ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R GlobalTheory.ProjBlowup GlobalTheory.ProjSpace
open GlobalTheory GlobalTheory.ProjBlowup

theorem GlobalTheory.ProjBlowup.eq_of_proportional :
    ∀ (R : Type) [CommRing R] (X W : Scheme.{0}) (L : LB X) (m : ℕ) (σ : Fin (m + 1) → L.Sec) (g : W ⟶ X) (ψ ψ' : W ⟶ PSpace R m), GeneratesAlong ⊤ σ g → ψ ≫ PSpace.str R m = ψ' ≫ PSpace.str R m → Proportional σ g ψ → Proportional σ g ψ' → ψ = ψ' := by sorry
