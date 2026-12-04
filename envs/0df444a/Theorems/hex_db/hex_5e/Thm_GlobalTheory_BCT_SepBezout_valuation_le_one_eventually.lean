-- Prove2me | Theorems.hex_db.hex_5e.Thm_GlobalTheory_BCT_SepBezout_valuation_le_one_eventually
-- name    : GlobalTheory.BCT.SepBezout.valuation_le_one_eventually
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:13:51.383596+00:00
-- url     : https://prove2.me/theorems/db5e228a-17e1-5785-9233-658b3b678563
-- title:
--   Sep Bezout: valuation le one eventually
-- statement:
--   The Sep Bezout construction uses the valuation le one eventually property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyBezoutSeparableDerivativeAdicIntegers.lean#L12-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EventuallyBezoutSeparableDerivativeAdicIntegers.lean#L12-L25

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_e7.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyBezoutSeparableDerivativeAdicIntegers
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.BCT GlobalTheory.BCT.SepBezout

theorem GlobalTheory.BCT.SepBezout.valuation_le_one_eventually {E : Type} [Field E] [NumberField E] (x : E) :
    ∀ᶠ w : HeightOneSpectrum (𝓞 E) in cofinite, w.valuation E x ≤ 1 := by sorry
