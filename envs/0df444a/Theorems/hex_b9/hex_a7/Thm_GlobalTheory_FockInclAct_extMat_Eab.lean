-- Prove2me | Theorems.hex_b9.hex_a7.Thm_GlobalTheory_FockInclAct_extMat_Eab
-- name    : GlobalTheory.FockInclAct.extMat_Eab
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:53:43.714719+00:00
-- url     : https://prove2.me/theorems/b9a76a7c-831b-5afc-91bf-cb098bee71d8
-- title:
--   Fock Incl Act: ext Mat Eab
-- statement:
--   The Fock Incl Act construction uses the ext Mat Eab property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialInclusionFockActionComm.lean#L54-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialInclusionFockActionComm.lean#L54-L65

import Mathlib
import Definitions.hex_81.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IncMatTransposeConjTranspose
import Definitions.hex_14.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialInclusionFockActionComm
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField Formalism.BasicNotions.TH GlobalTheory.RealLift GlobalTheory.FockIncl GlobalTheory.FockInclK
noncomputable section
open GlobalTheory GlobalTheory.FockInclAct
variable {P Q R S : ℕ} (r₀ : Fin (R + 1)) (s₀ : Fin (S + 1))

theorem GlobalTheory.FockInclAct.extMat_Eab (c d : Ix R S) : extMat r₀ s₀ (Eab c d) = Eab (skipIx r₀ s₀ c) (skipIx r₀ s₀ d) := by sorry
