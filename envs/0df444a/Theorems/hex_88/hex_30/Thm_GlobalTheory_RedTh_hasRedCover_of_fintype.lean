-- Prove2me | Theorems.hex_88.hex_30.Thm_GlobalTheory_RedTh_hasRedCover_of_fintype
-- name    : GlobalTheory.RedTh.hasRedCover_of_fintype
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T06:14:35.520886+00:00
-- url     : https://prove2.me/theorems/883057c6-1673-5489-aa7f-0aa5b02ed956
-- title:
--   Red Th: has Red Cover of fintype
-- statement:
--   The Red Th construction uses the has Red Cover of fintype property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasPolyhedralCoverBalancedFormsCMField.lean#L18-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/HasPolyhedralCoverBalancedFormsCMField.lean#L18-L27

import Mathlib
import Definitions.hex_c6.hex_31.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsSiegelZeroFront
import Definitions.hex_6d.hex_10.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPosDefBalancedRealFormCmFieldStatement
import Definitions.hex_43.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SiegelGramMemConeIntegerSquaresStatement
import Definitions.hex_a1.hex_b0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAdaptedSiegelBasisBalancedFormsStatement
import Definitions.hex_9d.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FiniteBalancedCmIntegersActionsSiegelReducedStatement
import Definitions.hex_aa.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HasPolyhedralCoverBalancedFormsCMField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix NumberField GlobalTheory.PolFan ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.RedTh
variable {O X : Type} [CommRing O] [AddCommGroup X] [Module O X]

theorem GlobalTheory.RedTh.hasRedCover_of_fintype (bar : O → O) {ι : Type} [Fintype ι] (f : ι → LinearMap.BilinForm ℤ X)
    (h1 : ∀ i y z, f i y z = f i z y) (h2 : ∀ i y, 0 ≤ f i y y)
    (h : ∀ B ∈ psdCone bar X, ∃ (e : X ≃ₗ[O] X) (c : ι → ℝ), (∀ i, 0 ≤ c i) ∧
      pullR e.toLinearMap B = ∑ i, c i • toReal (f i)) : HasRedCover bar X := by sorry
