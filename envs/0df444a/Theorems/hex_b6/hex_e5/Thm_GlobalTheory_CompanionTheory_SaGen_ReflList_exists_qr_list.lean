-- Prove2me | Theorems.hex_b6.hex_e5.Thm_GlobalTheory_CompanionTheory_SaGen_ReflList_exists_qr_list
-- name    : GlobalTheory.CompanionTheory.SaGen.ReflList.exists_qr_list
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T22:16:47.914631+00:00
-- url     : https://prove2.me/theorems/b6e5d805-de9c-59ac-a5cd-2dd32ad143fb
-- title:
--   Refl List: exists qr list
-- statement:
--   The Refl List construction uses the exists qr list property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryProductReflections.lean#L260-L267
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryProductReflections.lean#L260-L267

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_2d.hex_1b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousSingleV
import Definitions.hex_5d.hex_b1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryProductReflections
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published Sa2 GlobalTheory.CompanionTheory.SaGen
open scoped TensorProduct Topology Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SaGen GlobalTheory.CompanionTheory.SaGen.ReflList
open Formalism.UG (hform UJ cT)
variable {R : Type} [CommRing R] {M : ℕ} (c : R →+* R) (Jm : Matrix (Fin M) (Fin M) R)

theorem GlobalTheory.CompanionTheory.SaGen.ReflList.exists_qr_list {R : Type} [CommRing R] (c : R →+* R) (hc : ∀ x, c (c x) = x) (hN : NormOneGen c) {M : ℕ}
    (Jm : Matrix (Fin M) (Fin M) R) (hJ : ∀ i j, c (Jm j i) = Jm i j) (e : Fin M → Fin M → R)
    (ho : ∀ i j, i ≠ j → Formalism.UG.hform c Jm (e i) (e j) = 0)
    (hu : ∀ i, IsUnit (Formalism.UG.hform c Jm (e i) (e i))) (hdet : IsUnit (Matrix.of e).det)
    (x : GL (Fin M) R) (hx : x ∈ Formalism.UG.UJ c Jm) :
    ∃ l : List (GL (Fin M) R), (∀ y ∈ l, y ∈ Formalism.UG.UJ c Jm ∧ IsQR c Jm (y : Matrix (Fin M) (Fin M) R)) ∧
      l.prod = x := by sorry
