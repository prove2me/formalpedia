-- Prove2me | Theorems.hex_b1.hex_a1.Thm_GlobalTheory_InertRhoLaw_eq_of_tens_eq
-- name    : GlobalTheory.InertRhoLaw.eq_of_tens_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:10:46.185341+00:00
-- url     : https://prove2.me/theorems/b1a10e3a-6297-58aa-b516-507b31ec7d9a
-- title:
--   Inert Rho Law: eq of tens eq
-- statement:
--   The Inert Rho Law construction uses the eq of tens eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceLocalHeisenbergOperatorsLaw.lean#L32-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InertPlaceLocalHeisenbergOperatorsLaw.lean#L32-L45

import Mathlib
import Definitions.hex_e8.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsInertLocalUniformizerImports
import Definitions.hex_ab.hex_b6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsComplementaryAdelicSchwartzRestFunction
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_53.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousAtPlace
import Definitions.hex_7f.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InertPlaceLocalHeisenbergOperatorsLaw
import Theorems.hex_98.hex_1d.Thm_GlobalTheory_TensUniq_eq_of_tens_eq

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.InertRhoLaw

theorem GlobalTheory.InertRhoLaw.eq_of_tens_eq {F : Type} [Field F] [NumberField F] (v : Pl F) {κ : Type} [Fintype κ] {r : (κ → AF F) → ℂ}
    (hr : ∀ x z, At (evFin F v) z → r (x + z) = r x) (h0 : r 0 ≠ 0) {φ₁ φ₂ : (κ → Fv F v) → ℂ}
    (h : tens (evFin F v) φ₁ r = tens (evFin F v) φ₂ r) : φ₁ = φ₂ := by sorry
