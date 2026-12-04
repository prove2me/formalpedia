-- Prove2me | Theorems.hex_60.hex_2d.Thm_GlobalTheory_FieldPair_EtForm_polyDer_X
-- name    : GlobalTheory.FieldPair.EtForm.polyDer_X
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T12:53:55.930565+00:00
-- url     : https://prove2.me/theorems/602d595d-b8cd-5555-ac52-5815aedeb4b9
-- title:
--   Et Form: poly Der X
-- statement:
--   The Et Form construction uses the poly Der X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrderDifferentialFormEtTower.lean#L85-L86
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrderDifferentialFormEtTower.lean#L85-L86

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_9d.hex_42.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_ExistsBasisKaehlerOfAlgebraicIndependent
import Definitions.hex_bb.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrderDifferentialFormEtTower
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
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.EtForm
open KaehlerDifferential MvPolynomial TrivSqZeroExt
variable {k R S : Type} [CommRing k] [CommRing R] [CommRing S] [Algebra k R] [Algebra k S]
  [Algebra R S] [IsScalarTower k R S] {r : ℕ}
  [Algebra (MvPolynomial (Fin r) R) S] [IsScalarTower R (MvPolynomial (Fin r) R) S]

theorem GlobalTheory.FieldPair.EtForm.polyDer_X (δ : Derivation k R S) (v : Fin r → S) (i : Fin r) : polyDer δ v (X i) = v i := by sorry
