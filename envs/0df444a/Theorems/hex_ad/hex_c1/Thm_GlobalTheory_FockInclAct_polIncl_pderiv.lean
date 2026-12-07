-- Prove2me | Theorems.hex_ad.hex_c1.Thm_GlobalTheory_FockInclAct_polIncl_pderiv
-- name    : GlobalTheory.FockInclAct.polIncl_pderiv
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:52:59.689239+00:00
-- url     : https://prove2.me/theorems/adc1c6a6-a133-586d-a86d-9f621379c578
-- title:
--   Fock Incl Act: pol Incl pderiv
-- statement:
--   The Fock Incl Act construction uses the pol Incl pderiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialInclusionFockActionComm.lean#L20-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialInclusionFockActionComm.lean#L20-L23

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

theorem GlobalTheory.FockInclAct.polIncl_pderiv (a : Ix P Q) (c : Ix R S) (f : Pol P Q R S) :
    polIncl P Q r₀ s₀ (MvPolynomial.pderiv (a, c) f) =
      MvPolynomial.pderiv (a, skipIx r₀ s₀ c) (polIncl P Q r₀ s₀ f) := by sorry
