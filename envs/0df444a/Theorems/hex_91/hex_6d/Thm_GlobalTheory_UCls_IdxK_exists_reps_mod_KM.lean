-- Prove2me | Theorems.hex_91.hex_6d.Thm_GlobalTheory_UCls_IdxK_exists_reps_mod_KM
-- name    : GlobalTheory.UCls.IdxK.exists_reps_mod_KM
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T11:01:09.399299+00:00
-- url     : https://prove2.me/theorems/916ddb34-bb95-5db1-9d78-d503a12b4816
-- title:
--   Idx K: exists reps mod KM
-- statement:
--   The Idx K construction uses the exists reps mod KM property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRepsModKM.lean#L163-L227
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsRepsModKM.lean#L163-L227

import Mathlib
import Definitions.hex_a1.hex_a7.Def_Development_AbelianVarietyTheory_Statements_PlaceShiftStatements_DefiniteBound
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_49.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsGensModNsmulOfFgNumberFieldStatement
import Definitions.hex_39.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeModRepsCardLeStatement
import Definitions.hex_f9.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRepsModKM
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Matrix GlobalTheory.AdLat GlobalTheory.UCls ReciprocityTheory.ChartRestriction.G.FD
open scoped TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.UCls GlobalTheory.UCls.IdxK

theorem GlobalTheory.UCls.IdxK.exists_reps_mod_KM : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r M : ℕ) (G : Matrix (Fin r) (Fin r) E)
    (Λ : Submodule (𝓞 E) (Fin r → E)), 1 ≤ M → SelfDualLat G Λ →
    ∃ S : Finset (Matrix (Fin r) (Fin r) (RA (maximalRealSubfield E) E)), S.card ≤ M ^ (2 * fdeg E * r ^ 2) ∧
      ∀ g, IsKM (IsCMField.complexConj E) G (Λ : Set (Fin r → E)) 1 g → g.det = 1 →
        ∃ s ∈ S, IsKM (IsCMField.complexConj E) G (Λ : Set (Fin r → E)) 1 s ∧ s.det = 1 ∧
          ∃ k, IsKM (IsCMField.complexConj E) G (Λ : Set (Fin r → E)) M k ∧ g = s * k := by sorry
