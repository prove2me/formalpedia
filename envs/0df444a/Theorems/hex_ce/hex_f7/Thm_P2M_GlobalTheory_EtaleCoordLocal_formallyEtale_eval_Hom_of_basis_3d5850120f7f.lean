-- Prove2me | Theorems.hex_ce.hex_f7.Thm_P2M_GlobalTheory_EtaleCoordLocal_formallyEtale_eval_Hom_of_basis_3d5850120f7f
-- name    : P2M_GlobalTheory_EtaleCoordLocal_formallyEtale_eval_Hom_of_basis_3d5850120f7f
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:01:41.458237+00:00
-- url     : https://prove2.me/theorems/cef7b3a6-2304-531f-8bff-e3bdb0fe39d8
-- title:
--   P2 M Global Theory Etale Coord Local formally Etale eval Hom of basis 3d5850120f7f: P2 M Global Theory Etale Coord Local formally Etale eval Hom of basis 3d5850120f7f
-- statement:
--   The P2 M Global Theory Etale Coord Local formally Etale eval Hom of basis 3d5850120f7f construction uses the P2 M Global Theory Etale Coord Local formally Etale eval Hom of basis 3d5850120f7f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleCoordsLocalRingOfVarietyPointResidueC.lean#L137-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsEtaleCoordsLocalRingOfVarietyPointResidueC.lean#L137-L164

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_1b.hex_10.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTranscendenceBasisOfKaehlerWedgeFreeGenerator
import Definitions.hex_3d.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ChainRuleAndJacobianCriterion
import Definitions.hex_b1.hex_c0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsEtaleCoordsLocalRingOfVarietyPointResidueC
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
open IsLocalRing KaehlerDifferential

theorem P2M_GlobalTheory_EtaleCoordLocal_formallyEtale_eval_Hom_of_basis_3d5850120f7f (k A : Type) [CommRing k] [CommRing A] [Algebra k A]
    [Algebra.FormallySmooth k A] {r : ℕ} (τ : Fin r → A) (b : Module.Basis (Fin r) A Ω[A⁄k])
    (hb : ∀ i, b i = D k A (τ i)) : (MvPolynomial.eval₂Hom (algebraMap k A) τ).FormallyEtale := by sorry

alias «GlobalTheory».«EtaleCoordLocal».«formallyEtale_eval₂Hom_of_basis» := P2M_GlobalTheory_EtaleCoordLocal_formallyEtale_eval_Hom_of_basis_3d5850120f7f
