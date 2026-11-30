-- Prove2me | Theorems.hex_96.hex_18.Thm_GlobalTheory_CompanionTheory_Formal_IsoThick_tmul_one_eq_zero_iff
-- name    : GlobalTheory.CompanionTheory.Formal.IsoThick.tmul_one_eq_zero_iff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T07:58:15.364337+00:00
-- url     : https://prove2.me/theorems/9618dad1-09e6-4c9d-ad32-380b72a8cfa6
-- title:
--   Iso Thick: tmul one eq zero iff
-- statement:
--   The Iso Thick construction uses the tmul one eq zero iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsoOfThickenings.lean#L68-L72
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsoOfThickenings.lean#L68-L72

import Mathlib
import Definitions.hex_6d.hex_1e.Def_PositivityTheory_PublishedTheorems_TowerLemmas_FormalTowerLemmas_Imports
import Definitions.hex_1f.hex_70.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__FormalAlgebraisation_7c2ebf494af3a4ae
import Definitions.hex_55.hex_5f.Def_PositivityTheory_PublishedTheorems_UnitKilling_UnitAnnihilation_UnitAnnihilators_ExistsUnitKillsOfIdempotent
import Definitions.hex_5c.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsoOfThickenings
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry ReciprocityTheory.ChartRestriction.G.Out PositivityTheory.FormalThickening
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Formal GlobalTheory.CompanionTheory.Formal.IsoThick
open TensorProduct

theorem GlobalTheory.CompanionTheory.Formal.IsoThick.tmul_one_eq_zero_iff {R M : Type} [CommRing R] [AddCommGroup M] [Module R M] (K : Ideal R)
    (m : M) : m ⊗ₜ[R] (1 : R ⧸ K) = 0 ↔ m ∈ (K • ⊤ : Submodule R M) := by sorry
