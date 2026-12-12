-- Prove2me | Theorems.hex_90.hex_8e.Thm_GlobalTheory_AltLattice_pairing_change
-- name    : GlobalTheory.AltLattice.pairing_change
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T10:50:06.456624+00:00
-- url     : https://prove2.me/theorems/908e9412-2394-5456-9fc1-203cd71cd86b
-- title:
--   Alt Lattice: pairing change
-- statement:
--   The Alt Lattice construction uses the pairing change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingPairingOnLattice.lean#L99-L125
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlternatingPairingOnLattice.lean#L99-L125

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

theorem GlobalTheory.AltLattice.pairing_change (B : LinearMap.BilinForm F V) (hB : ∀ z, B z z = 0) (L : Set V) {v w : V}
    (hw : B w v = 1) (I K : FractionalIdeal (𝓞 F)⁰ F)
    (hL : ∀ x, x ∈ L ↔ ∃ a ∈ I, ∃ t ∈ K, x = a • v + t • w) (α β t : F) :
    (∃ z ∈ L, t = B z (α • v + β • w)) ↔
      t ∈ FractionalIdeal.spanSingleton (𝓞 F)⁰ α * K + FractionalIdeal.spanSingleton (𝓞 F)⁰ β * I := by sorry
