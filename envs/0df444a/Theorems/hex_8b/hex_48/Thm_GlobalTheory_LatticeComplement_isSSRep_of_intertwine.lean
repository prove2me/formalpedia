-- Prove2me | Theorems.hex_8b.hex_48.Thm_GlobalTheory_LatticeComplement_isSSRep_of_intertwine
-- name    : GlobalTheory.LatticeComplement.isSSRep_of_intertwine
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T01:08:30.751941+00:00
-- url     : https://prove2.me/theorems/8b482750-3652-4cb4-a077-9186f648eb4b
-- title:
--   Lattice Complement: is SSRep of intertwine
-- statement:
--   The Lattice Complement construction uses the is SSRep of intertwine property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLatticeComplement.lean#L17-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsLatticeComplement.lean#L17-L57

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_22.hex_46.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ColRepSemisimple
import Definitions.hex_c5.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEigenvectorOfTraceEqAddCharacter
import Definitions.hex_27.hex_32.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLatticeComplement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.LatticeComplement
open Formalism.MainNotions.N Polynomial Matrix
variable {Γ : Type} [Group Γ]
open Polynomial Matrix
variable {Γ : Type} [Group Γ]

theorem GlobalTheory.LatticeComplement.isSSRep_of_intertwine {k : Type} [Field k] {a b : ℕ} (ρ : Γ →* GL (Fin a) k)
    (ρ₁ : Γ →* GL (Fin b) k) (E : Matrix (Fin b) (Fin a) k) (P : Matrix (Fin a) (Fin b) k)
    (hEP : E * P = 1)
    (hint : ∀ g, ((ρ g : GL (Fin a) k) : Matrix (Fin a) (Fin a) k) * P =
      P * ((ρ₁ g : GL (Fin b) k) : Matrix (Fin b) (Fin b) k))
    (hρ : _root_.Formalism.MainNotions.N.IsSSRep ρ) : _root_.Formalism.MainNotions.N.IsSSRep ρ₁ := by sorry
