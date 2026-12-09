-- Prove2me | Theorems.hex_c3.hex_5b.Thm_GlobalTheory_BlockSymm_splitEquiv_X_ne
-- name    : GlobalTheory.BlockSymm.splitEquiv_X_ne
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-08T17:15:21.782873+00:00
-- url     : https://prove2.me/theorems/c35ba440-c78c-5e8f-af1e-f2f09b359e2c
-- title:
--   Block Symm: split Equiv X ne
-- statement:
--   The Block Symm construction uses the split Equiv X ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SymmetricPolyChernRoots.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/SymmetricPolyChernRoots.lean#L33-L36

import Mathlib
import Definitions.hex_5a.hex_af.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__MumfordProportionality_1c657ce3df292e7e
import Definitions.hex_c2.hex_71.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_SigmaSplitSymmInl
import Definitions.hex_fc.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricPolyChernRoots
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory MvPolynomial NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.Toroidal GlobalTheory.ShFam GlobalTheory.ProjVar GlobalTheory.FlagBundle GlobalTheory.GoodMetric
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.BlockSymm
variable (R : Type) [CommRing R] {ι : Type} (m : ι → ℕ)
variable {m} [DecidableEq ι] (τ₀ : ι)

theorem GlobalTheory.BlockSymm.splitEquiv_X_ne {τ : ι} (h : τ ≠ τ₀) (i : Fin (m τ)) :
    splitEquiv R τ₀ (X (⟨τ, i⟩ : Root m)) = C (X ⟨⟨τ, h⟩, i⟩) := by sorry
