-- Prove2me | Theorems.hex_a1.hex_66.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Flat_PlaceOrd_genMap_stalkMap__48598f810909
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Flat_PlaceOrd_genMap_stalkMap__48598f810909
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T22:53:41.833453+00:00
-- url     : https://prove2.me/theorems/a16604f9-4405-5ebe-80a1-94723921c6a1
-- title:
--   P2 M Global Theory Companion Theory Ar Flat Place Ord gen Map stalk Map  48598f810909: P2 M Global Theory Companion Theory Ar Flat Place Ord gen Map stalk Map  48598f810909
-- statement:
--   The P2 M Global Theory Companion Theory Ar Flat Place Ord gen Map stalk Map  48598f810909 construction uses the P2 M Global Theory Companion Theory Ar Flat Place Ord gen Map stalk Map  48598f810909 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProperDvrModelLatticeValuation.lean#L28-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/ProperDvrModelLatticeValuation.lean#L28-L35

import Mathlib
import Definitions.hex_3b.hex_96.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsPullWedge
import Definitions.hex_e8.hex_83.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsConnectedZeroSetOfIsProperStatement
import Definitions.hex_58.hex_c8.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_LineDegreeSpecialFibreStatement
import Definitions.hex_12.hex_63.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_StalkClosedPointToGermTop
import Definitions.hex_18.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_ProperDvrModelLatticeValuation
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsDedekindDomain MvPolynomial
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Fl
open scoped ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Flat GlobalTheory.CompanionTheory.Ar.Flat.PlaceOrd
variable {X X' : Scheme.{0}} {Ω : Type} [Field Ω]

theorem P2M_GlobalTheory_CompanionTheory_Ar_Flat_PlaceOrd_genMap_stalkMap__48598f810909 (ξ' : Spec (CommRingCat.of Ω) ⟶ X') (g : X' ⟶ X) (q : Cpt ξ')
    (h : genPt (ξ' ≫ g) ⤳ g q.1) (s : X.presheaf.stalk (g q.1)) :
    genMap ξ' q ((g.stalkMap q.1).hom s) = genMap (ξ' ≫ g) ⟨g q.1, h⟩ s := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Flat».«PlaceOrd».«genMap_stalkMap₀» := P2M_GlobalTheory_CompanionTheory_Ar_Flat_PlaceOrd_genMap_stalkMap__48598f810909
