-- Prove2me | Theorems.hex_4d.hex_d9.Thm_GlobalTheory_EtaleCoordLocal_exists_etaleCoords
-- name    : GlobalTheory.EtaleCoordLocal.exists_etaleCoords
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:01:59.441632+00:00
-- url     : https://prove2.me/theorems/4dd9ee5d-1511-52fa-a15c-66b345e3633b
-- title:
--   Etale Coord Local: exists etale Coords
-- statement:
--   The Etale Coord Local construction uses the exists etale Coords property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleCoordsLocalRingOfVarietyPointResidueC.lean#L172-L228
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleCoordsLocalRingOfVarietyPointResidueC.lean#L172-L228

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_1b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranscendenceBasisOfKaehlerWedgeFreeGenerator
import Definitions.hex_3d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ChainRuleAndJacobianCriterion
import Definitions.hex_b1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleCoordsLocalRingOfVarietyPointResidueC
import Theorems.hex_19.hex_f2.Thm_GlobalTheory_IsGradedMap_codRestrict

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.Cartier GlobalTheory.TopForm GlobalTheory.Discrepancy GlobalTheory.FieldPair
open scoped TensorProduct
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.EtaleCoordLocal
open IsLocalRing

theorem GlobalTheory.EtaleCoordLocal.exists_etaleCoords : ∀ {κ' : Type} [Field κ'] [Algebra ℂ κ'] (B : Subring κ')
    (hB : IsLocModel (algebraMap ℂ κ') B),
    RatRes (algebraMap ℂ κ') B → ((algebraMap ℂ κ').codRestrict B hB.const_mem).FormallySmooth →
    ∃ (r : ℕ) (τ : Fin r → B),
      (letI := hB.isLocalRing; IsLocalRing.maximalIdeal B = Ideal.span (Set.range τ)) ∧
      (MvPolynomial.eval₂Hom ((algebraMap ℂ κ').codRestrict B hB.const_mem) τ).FormallyEtale ∧
      TrBasis (algebraMap ℂ κ') (fun i => (τ i : κ')) := by sorry
