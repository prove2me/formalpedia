-- Prove2me | Theorems.hex_aa.hex_d4.Thm_GlobalTheory_GLq_GalSer_list_map
-- name    : GlobalTheory.GLq.GalSer.list_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T22:27:30.200083+00:00
-- url     : https://prove2.me/theorems/aad485c8-2ba9-5eaa-b7c7-62ea65248f9c
-- title:
--   Gal Ser: list map
-- statement:
--   The Gal Ser construction uses the list map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RootsMinpolyPhi.lean#L222-L242
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/RootsMinpolyPhi.lean#L222-L242

import Mathlib
import Definitions.hex_65.hex_c4.Def_Formalism_SharpRestriction_LevelLetterCocycles_ArithmeticCylinders
import Definitions.hex_1e.hex_0b.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LabelDatum
import Definitions.hex_70.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComplexFieldAutActsHarishChandraCharactersStatement
import Definitions.hex_bd.hex_7c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_RootsMinpolyPhi
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.GLq Formalism.MainNotions.ArithmeticCylinders Polynomial
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.GLq GlobalTheory.GLq.GalSer
open Formalism.CyclotomicNorms
variable {g : ℕ} [Fact g.Prime]

theorem GlobalTheory.GLq.GalSer.list_map (L : LabelDatum g) (τ : ℂ ≃+* ℂ) (Q : List ((ZMod g)[X] × Pc g))
    (hQ : ∀ p ∈ Q, IsCuspOf L p.1 p.2.2) :
    ∃ Q' : List ((ZMod g)[X] × Pc g), (∀ p ∈ Q', IsCuspOf L p.1 p.2.2) ∧
      Q'.map Prod.snd = (Q.map Prod.snd).map (fun p => (⟨p.1, τ ∘ p.2⟩ : Pc g)) ∧
      (Q.map Prod.fst).prod.Monic ∧ Rel L τ (Q.map Prod.fst).prod (Q'.map Prod.fst).prod := by sorry
