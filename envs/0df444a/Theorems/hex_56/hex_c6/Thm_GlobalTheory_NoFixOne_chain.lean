-- Prove2me | Theorems.hex_56.hex_c6.Thm_GlobalTheory_NoFixOne_chain
-- name    : GlobalTheory.NoFixOne.chain
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:20:33.94383+00:00
-- url     : https://prove2.me/theorems/56c64df6-dff9-5df7-89f0-be6b6c2d31d6
-- title:
--   No Fix One: chain
-- statement:
--   The No Fix One construction uses the chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionVanishing.lean#L10-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionVanishing.lean#L10-L27

import Mathlib
import Definitions.hex_8a.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFockMap
import Definitions.hex_73.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FockActionVanishing
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.NoFixOne
open MvPolynomial Formalism.BasicNotions.TH

theorem GlobalTheory.NoFixOne.chain {σ : Type} [Fintype σ] [DecidableEq σ] (p : σ → Polynomial ℂ) (f : MvPolynomial σ ℂ) :
    Polynomial.derivative (MvPolynomial.aeval p f) =
      ∑ l, MvPolynomial.aeval p (MvPolynomial.pderiv l f) * Polynomial.derivative (p l) := by sorry
