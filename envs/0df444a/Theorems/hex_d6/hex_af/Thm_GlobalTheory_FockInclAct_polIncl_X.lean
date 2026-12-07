-- Prove2me | Theorems.hex_d6.hex_af.Thm_GlobalTheory_FockInclAct_polIncl_X
-- name    : GlobalTheory.FockInclAct.polIncl_X
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:51:44.976293+00:00
-- url     : https://prove2.me/theorems/d6afd5b6-9434-56ec-a6a1-8b7daa4ba974
-- title:
--   Fock Incl Act: pol Incl X
-- statement:
--   The Fock Incl Act construction uses the pol Incl X property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialInclusionFockActionComm.lean#L25-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialInclusionFockActionComm.lean#L25-L27

import Mathlib
import Definitions.hex_81.hex_04.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IncMatTransposeConjTranspose
import Definitions.hex_14.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialInclusionFockActionComm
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

theorem GlobalTheory.FockInclAct.polIncl_X (a : Ix P Q) (c : Ix R S) :
    polIncl P Q r₀ s₀ (MvPolynomial.X (a, c)) = MvPolynomial.X (a, skipIx r₀ s₀ c) := by sorry
