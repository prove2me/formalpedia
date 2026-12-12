-- Prove2me | Theorems.hex_72.hex_d5.Thm_GlobalTheory_AltLattice_fracIdeal_pairing
-- name    : GlobalTheory.AltLattice.fracIdeal_pairing
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:49:50.423386+00:00
-- url     : https://prove2.me/theorems/72d5d60b-2431-5ad2-b365-5bc658dffa03
-- title:
--   Alt Lattice: frac Ideal pairing
-- statement:
--   The Alt Lattice construction uses the frac Ideal pairing property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingPairingOnLattice.lean#L29-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingPairingOnLattice.lean#L29-L36

import Mathlib
import Definitions.hex_56.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_JetAnalytic
import Definitions.hex_93.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingFormLatticeIntegralityStatement
import Definitions.hex_67.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeFormIdealGeneratesDualVectorStatement
import Definitions.hex_f6.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeFormIdealDualVectorIntegralStatement
import Definitions.hex_eb.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeVectorPairingOneIdealMultipleStatement
import Definitions.hex_3a.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeFormIdealPairOfVectorsStatement
import Definitions.hex_61.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FractionalIdealCoprimeElementExistsStatement
import Definitions.hex_29.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlternatingPairingOnLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult GlobalTheory.CMVal GlobalTheory.LatVal GlobalTheory.LatJet
open GlobalTheory.IndefiniteRowSideFullHecke.DefiningCoordinates (defCoord polydisc)
open scoped nonZeroDivisors
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AltLattice
variable {F V : Type} [Field F] [NumberField F] [AddCommGroup V] [Module F V]

theorem GlobalTheory.AltLattice.fracIdeal_pairing (hV : Module.finrank F V = 2) (B : LinearMap.BilinForm F V)
    (hB : ∀ z, B z z = 0) (L : Set V) (hL0 : (0 : V) ∈ L)
    (hLadd : ∀ x ∈ L, ∀ x' ∈ L, x + x' ∈ L) (hLsmul : ∀ (a : 𝓞 F), ∀ x ∈ L, (a : F) • x ∈ L)
    (J : FractionalIdeal (𝓞 F)⁰ F) (hJ : J ≠ 0) (hval : ∀ z ∈ L, ∀ w ∈ L, B z w ∈ J)
    (hspan : ∀ t ∈ J, t ∈ Submodule.span (𝓞 F) {t | ∃ z ∈ L, ∃ w ∈ L, t = B z w})
    {v : V} (hv : v ≠ 0) :
    ∃ K : FractionalIdeal (𝓞 F)⁰ F, K ≠ 0 ∧ ∀ t, t ∈ K ↔ ∃ z ∈ L, t = B z v := by sorry
