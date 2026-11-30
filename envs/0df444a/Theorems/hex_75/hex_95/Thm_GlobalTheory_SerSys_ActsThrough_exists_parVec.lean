-- Prove2me | Theorems.hex_75.hex_95.Thm_GlobalTheory_SerSys_ActsThrough_exists_parVec
-- name    : GlobalTheory.SerSys.ActsThrough.exists_parVec
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T05:53:50.267852+00:00
-- url     : https://prove2.me/theorems/7595afe2-a952-4ac2-b16d-6afa6b9679db
-- title:
--   Acts Through: exists par Vec
-- statement:
--   The Acts Through construction uses the exists par Vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/DetCharacterMemPrincipalCongruenceFixedVectors.lean#L321-L328
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/NonGaloisDescent/DetCharacterMemPrincipalCongruenceFixedVectors.lean#L321-L328

import Mathlib
import Definitions.hex_8d.hex_85.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_IsCharLab
import Definitions.hex_ca.hex_0e.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_PadicIntGLSmulMemPrincipalCongruenceFixed
import Definitions.hex_83.hex_7f.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_InjPrimeTo
import Definitions.hex_21.hex_e0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_SmoothPartStable
import Definitions.hex_da.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DetCharacterIrreducibleLabel
import Definitions.hex_c4.hex_48.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_DetCharacterMemPrincipalCongruenceFixedVectors
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.SerSys
open Polynomial GlobalTheory.GLq GlobalTheory.GLp Formalism.BasicNotions Formalism.MainNotions.N Formalism.MainNotions.ArithmeticCylinders
open scoped Classical
variable {g : ℕ} [Fact g.Prime]
attribute [local instance] GlobalTheory.SerSys.factTypePrime

theorem GlobalTheory.SerSys.ActsThrough.exists_parVec {n r t : ℕ} {π : QRep g n} {χ : (ZMod g)ˣ →* ℂˣ} {M : Type} [AddCommGroup M] [Module ℂ M]
    {W : Submodule ℂ M} {act : MonoidAlgebra ℂ (Gn g r) → Module.End ℂ M} (H : ActsThrough π r t χ W act) {F : M}
    (hF : F ∈ W) {a : MonoidAlgebra ℂ (Gn g r)} (ha : a ∈ Subalgebra.center ℂ (MonoidAlgebra ℂ (Gn g r)))
    (h0 : act a F ≠ 0) : ∃ u, IsParVec π.ρ r t χ u ∧ actTop π.ρ r t a u ≠ 0 := by sorry
