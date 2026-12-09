-- Prove2me | Theorems.hex_5d.hex_6e.Thm_GlobalTheory_HodgeSmooth_form_dualGram_chg
-- name    : GlobalTheory.HodgeSmooth.form_dualGram_chg
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-09T00:39:00.692999+00:00
-- url     : https://prove2.me/theorems/5d6eebc7-565f-521a-880a-b5aea71026c5
-- title:
--   Hodge Smooth: form dual Gram chg
-- statement:
--   The Hodge Smooth construction uses the form dual Gram chg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCInfOfIsDualRiemann.lean#L27-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsCInfOfIsDualRiemann.lean#L27-L42

import Mathlib
import Definitions.hex_c1.hex_59.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsFlagModelHermSum
import Definitions.hex_9c.hex_a9.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__EqOfIsometricTrivShift_3fe2b75811f752db
import Definitions.hex_01.hex_f9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSemiAbelianExponentialAlongDisc
import Definitions.hex_92.hex_59.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContDiffAtGramOfImFormConst
import Definitions.hex_23.hex_12.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEquivOfExp
import Definitions.hex_e3.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicAbelianLogarithmStatement
import Definitions.hex_0e.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCInfOfIsDualRiemann
import Theorems.hex_ec.hex_c8.Thm_GlobalTheory_Degen_FormOnto_Rel_form
import Theorems.hex_4a.hex_60.Thm_GlobalTheory_Degen_FormalEmb_Rel_form
import Theorems.hex_64.hex_c5.Thm_GlobalTheory_FormCorr_Rel_form
import Theorems.hex_ea.hex_39.Thm_GlobalTheory_SS_Smoothening_Cov_single
import Theorems.hex_b0.hex_21.Thm_GlobalTheory_Unif_PolyStep_Rel_form

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Matrix Filter Topology MonoidalCategory
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.CxPts GlobalTheory.VB GlobalTheory.HermFrame
open scoped ComplexOrder ContDiff CategoryTheory.Obj MonObj
open GlobalTheory GlobalTheory.HodgeSmooth

theorem GlobalTheory.HodgeSmooth.form_dualGram_chg {n : ℕ} (T : (Fin n → ℂ) ≃L[ℂ] (Fin n → ℂ)) (H : Matrix (Fin n) (Fin n) ℂ)
    (φ ψ : (Fin n → ℂ) → ℂ) :
    form (dualGram H) (fun a => fderiv ℂ φ 0 (Pi.single a 1)) (fun a => fderiv ℂ ψ 0 (Pi.single a 1)) =
      form (dualGram (chg (LinearMap.toMatrix' (T : (Fin n → ℂ) →ₗ[ℂ] (Fin n → ℂ))) H))
        (fun a => fderiv ℂ (φ ∘ T) 0 (Pi.single a 1)) (fun a => fderiv ℂ (ψ ∘ T) 0 (Pi.single a 1)) := by sorry
