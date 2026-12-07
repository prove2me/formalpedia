-- Prove2me | Theorems.hex_71.hex_12.Thm_GlobalTheory_FockInclAct_polIncl_omE
-- name    : GlobalTheory.FockInclAct.polIncl_omE
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T10:51:38.50372+00:00
-- url     : https://prove2.me/theorems/71127d01-3c48-5c88-ab41-0bde563a27b7
-- title:
--   Fock Incl Act: pol Incl om E
-- statement:
--   The Fock Incl Act construction uses the pol Incl om E property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialInclusionFockActionComm.lean#L46-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialInclusionFockActionComm.lean#L46-L52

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

theorem GlobalTheory.FockInclAct.polIncl_omE (a : Ix P Q) (c d : Ix R S) (f : Pol P Q R S) :
    polIncl P Q r₀ s₀ (omE (a, c) (a, d) f) =
      omE (a, skipIx r₀ s₀ c) (a, skipIx r₀ s₀ d) (polIncl P Q r₀ s₀ f) := by sorry
