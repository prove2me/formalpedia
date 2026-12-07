-- Prove2me | Theorems.hex_63.hex_1b.Thm_GlobalTheory_T_exists_norm_of_equal_gram_traceForms
-- name    : GlobalTheory.T.exists_norm_of_equal_gram_traceForms
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T02:04:43.074037+00:00
-- url     : https://prove2.me/theorems/631ba071-4650-5c40-b998-d8ff8d8bea06
-- title:
--   T: exists norm of equal gram trace Forms
-- statement:
--   The T construction uses the exists norm of equal gram trace Forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormOfEqualGramTraceFormsStatement.lean#L13-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsNormOfEqualGramTraceFormsStatement.lean#L13-L14

import Mathlib
import Definitions.hex_0a.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormOfEqualGramTraceForms
import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_20.hex_d0.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_UnitLemmaGroup
import Definitions.hex_2b.hex_69.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsAevalEqOfSeparable
import Definitions.hex_7f.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SesqAsym
import Definitions.hex_6a.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_AntidiagTwistedNorm
import Definitions.hex_f6.hex_c6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsNormOfEqualGramTraceFormsStatement
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_norm_of_equal_gram_traceForms : ∀ (K : GlobalTheory.UnitLemma.UQ) (B : GlobalTheory.UnitLemma.InvAlg K), B.P.Separable → ∀ (ε : B.A), (ε = 1 ∨ ε = -1) → ∀ (a : ℕ) (β β' : B.Aˣ), B.σ (β : B.A) = β * (ε * B.g) → B.σ (β' : B.A) = β' * (ε * B.g) → ∀ b b' : Module.Basis (Fin a) K.E B.A, (∀ i j, B.herm β (b i) (b j) = B.herm β' (b' i) (b' j)) → ∃ t : B.Aˣ, (β' : B.A) = β * (t * B.σ t) := by sorry
