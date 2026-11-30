-- Prove2me | Theorems.hex_d8.hex_f6.Thm_GlobalTheory_ProjBlowup_exists_generates
-- name    : GlobalTheory.ProjBlowup.exists_generates
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:26:05.019845+00:00
-- url     : https://prove2.me/theorems/d8f63d02-95ed-47e7-8feb-67ea091cead0
-- title:
--   Proj Blowup: exists generates
-- statement:
--   The Proj Blowup construction uses the exists generates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSectionsGenerateIdealProjective.lean#L112-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSectionsGenerateIdealProjective.lean#L112-L145

import Mathlib
import Definitions.hex_25.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GeneratesAlong
import Definitions.hex_db.hex_94.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSectionsGenerateIdealProjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R GlobalTheory.ProjSpace
attribute [local instance] MvPolynomial.gradedAlgebra
open GlobalTheory GlobalTheory.ProjBlowup
variable {R : Type} [CommRing R] {N : ℕ} {X : Scheme.{0}}

theorem GlobalTheory.ProjBlowup.exists_generates (R : Type) [CommRing R] [IsNoetherianRing R] (X : Scheme.{0}) (s : X ⟶ Sp R)
    (hs : IsProjOver s) (J : X.IdealSheafData) :
    ∃ (L : LB X) (m : ℕ) (σ : Fin (m + 1) → L.Sec), Generates J σ := by sorry
