-- Prove2me | Theorems.hex_8f.hex_cd.Thm_GlobalTheory_KStabBridge_keeps_of_core
-- name    : GlobalTheory.KStabBridge.keeps_of_core
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-07T21:12:22.757332+00:00
-- url     : https://prove2.me/theorems/8fcd6bce-c8ca-5fe3-b7b7-b6fd07f7cadc
-- title:
--   KStab Bridge: keeps of core
-- statement:
--   The KStab Bridge construction uses the keeps of core property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InLatticeStabilizerAtPlaceOfSupportedStabilizer.lean#L171-L209
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/InLatticeStabilizerAtPlaceOfSupportedStabilizer.lean#L171-L209

import Mathlib
import Definitions.hex_e7.hex_a1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsSumFrame
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_OmSplitHalves
import Definitions.hex_44.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_InLatticeStabilizerAtPlaceOfSupportedStabilizer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl GlobalTheory.MixPer
open Filter Topology IsDedekindDomain NumberField
open GlobalTheory.IndefiniteRowSideFullHecke.UnramifiedCharacter (compFin)
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.KStabBridge
open scoped Matrix
variable {D : D7}
set_option maxHeartbeats 1000000

theorem GlobalTheory.KStabBridge.keeps_of_core (v : Pl D) {n : ℕ} (Ls : Set (Fin n → D.host.E))
    (M : Matrix (Fin n) (Fin n) (Af D.host.F ⊗[D.host.F] D.host.E))
    (hN : ∀ i j, (singleV D.host.F v 1 ⊗ₜ[D.host.F] (1 : D.host.E)) * (M i j - (1 : Matrix (Fin n) (Fin n) _) i j) =
      M i j - (1 : Matrix (Fin n) (Fin n) _) i j)
    (hcore : ∀ z, (singleV D.host.F v 1 ⊗ₜ[D.host.F] (1 : D.host.E)) • z = z →
      (z ∈ latHat D.host.F D.host.E Ls ↔ M *ᵥ z ∈ latHat D.host.F D.host.E Ls))
    (y : Fin n → Af D.host.F ⊗[D.host.F] D.host.E) :
    y ∈ latHat D.host.F D.host.E Ls ↔ M *ᵥ y ∈ latHat D.host.F D.host.E Ls := by sorry
