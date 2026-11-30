-- Prove2me | Theorems.hex_7a.hex_52.Thm_GlobalTheory_ProjBlowup_exists_pow_mul_pullForm_mem
-- name    : GlobalTheory.ProjBlowup.exists_pow_mul_pullForm_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-27T11:31:58.067135+00:00
-- url     : https://prove2.me/theorems/7a5212ab-19de-5562-9aca-a7daa89ee0ed
-- title:
--   Proj Blowup: exists pow mul pull Form mem
-- statement:
--   The Proj Blowup construction uses the exists pow mul pull Form mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSectionsGenerateIdealProjective.lean#L75-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSectionsGenerateIdealProjective.lean#L75-L91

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

theorem GlobalTheory.ProjBlowup.exists_pow_mul_pullForm_mem (φ : X ⟶ PSpace R N) [IsClosedImmersion φ] (J : X.IdealSheafData)
    {a : Fin (N + 1)} {d : ℕ} {F : MvPolynomial (Fin (N + 1)) R} (hF : F.IsHomogeneous d)
    (h : pullForm φ _ a le_rfl d F hF ∈ J.ideal (affChart φ a)) (b : Fin (N + 1)) :
    ∃ n, pullRatio φ _ b le_rfl a ^ n * pullForm φ _ b le_rfl d F hF ∈ J.ideal (affChart φ b) := by sorry
