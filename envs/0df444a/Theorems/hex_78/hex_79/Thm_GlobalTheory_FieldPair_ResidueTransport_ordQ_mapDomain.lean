-- Prove2me | Theorems.hex_78.hex_79.Thm_GlobalTheory_FieldPair_ResidueTransport_ordQ_mapDomain
-- name    : GlobalTheory.FieldPair.ResidueTransport.ordQ_mapDomain
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T12:55:33.849392+00:00
-- url     : https://prove2.me/theorems/78792898-9e4d-5fca-a543-89d838aa0b66
-- title:
--   Residue Transport: ord Q map Domain
-- statement:
--   The Residue Transport construction uses the ord Q map Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdQMapDomainResiduePlaceTransport.lean#L29-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/OrdQMapDomainResiduePlaceTransport.lean#L29-L32

import Mathlib
import Definitions.hex_a4.hex_56.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GeometricallyConnectedOfIsIsoRestrict_f3ea578707b0384e
import Definitions.hex_10.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsIsLocModelIsPrimeOf
import Definitions.hex_f5.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotDominatesTopPlace
import Definitions.hex_9c.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OrdQMapDomainResiduePlaceTransport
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
open GlobalTheory GlobalTheory.FieldPair GlobalTheory.FieldPair.ResidueTransport
variable {k M : Type} [Field k] [Field M] {c : k →+* M}

theorem GlobalTheory.FieldPair.ResidueTransport.ordQ_mapDomain {ι : Type} (P : Place c) (φ : ι →₀ ℚ) (f : ι → M) :
    P.ordQ (Finsupp.mapDomain f φ) = ∑ g ∈ φ.support, φ g * P.ord (f g) := by sorry
