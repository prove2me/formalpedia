-- Prove2me | Theorems.hex_ba.hex_de.Thm_GlobalTheory_NoFixOne_omE_pp
-- name    : GlobalTheory.NoFixOne.omE_pp
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:24:30.438226+00:00
-- url     : https://prove2.me/theorems/bade8302-8a0e-5029-8a62-b9899e952a86
-- title:
--   No Fix One: om E pp
-- statement:
--   The No Fix One construction uses the om E pp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionVanishing.lean#L120-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionVanishing.lean#L120-L127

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
variable {P Q R S : ℕ}

theorem GlobalTheory.NoFixOne.omE_pp (a b : Fin Q) (x : Fin S) (g : Pol P Q R S) :
    omE ((Sum.inr a : Ix P Q), (Sum.inr x : Ix R S)) (Sum.inr b, Sum.inr x) g =
      X (Sum.inr a, Sum.inr x) * pderiv (Sum.inr b, Sum.inr x) g + (if a = b then (1/2 : ℂ) else 0) • g := by sorry
