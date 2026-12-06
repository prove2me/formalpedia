-- Prove2me | Theorems.hex_a7.hex_d3.Thm_GlobalTheory_LatticeIntegralCoordinates_exists_basis_of_lattice
-- name    : GlobalTheory.LatticeIntegralCoordinates.exists_basis_of_lattice
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-05T21:04:23.592949+00:00
-- url     : https://prove2.me/theorems/a7d38891-b737-573e-98d1-32a5688dbd54
-- title:
--   Lattice Integral Coordinates: exists basis of lattice
-- statement:
--   The Lattice Integral Coordinates construction uses the exists basis of lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeEqIntegralCoords.lean#L10-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeEqIntegralCoords.lean#L10-L54

import Mathlib
import Definitions.hex_40.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorusOfSpec
import Definitions.hex_ec.hex_89.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedOrbitalIntegralSummandGoodPlaceIndicator
import Definitions.hex_56.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsOrthonormalBasisUnimodularHermitianLocalRi
import Definitions.hex_5c.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsWittBasis
import Definitions.hex_04.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_UnramifiedQuadraticNormsTraceUniformizerFactsStatement
import Definitions.hex_16.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeEqIntegralCoords
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_bc.hex_8a.Thm_Formalism_L2_Host_Frame_range

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.LatticeIntegralCoordinates

theorem GlobalTheory.LatticeIntegralCoordinates.exists_basis_of_lattice (O E V : Type) [CommRing O] [IsDomain O] [IsPrincipalIdealRing O]
    [Field E] [Algebra O E] [IsFractionRing O E] [AddCommGroup V] [Module E V] [Module O V]
    [IsScalarTower O E V] (L : Submodule O V) (hfg : L.FG)
    (hspan : Submodule.span E (L : Set V) = ⊤) :
    ∃ b : Module.Basis (Fin (Module.finrank E V)) E V,
      ∀ y : V, y ∈ L ↔ ∀ i, b.repr y i ∈ (algebraMap O E).range := by sorry
