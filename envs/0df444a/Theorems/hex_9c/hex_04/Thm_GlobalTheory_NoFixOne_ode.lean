-- Prove2me | Theorems.hex_9c.hex_04.Thm_GlobalTheory_NoFixOne_ode
-- name    : GlobalTheory.NoFixOne.ode
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T06:20:59.245652+00:00
-- url     : https://prove2.me/theorems/9c044396-de76-5650-8785-f3b600094c41
-- title:
--   No Fix One: ode
-- statement:
--   The No Fix One construction uses the ode property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionVanishing.lean#L29-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FockActionVanishing.lean#L29-L49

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

theorem GlobalTheory.NoFixOne.ode (ψ : Polynomial ℂ) (N : ℂ) (hN : 0 < N.re)
    (h : Polynomial.X * Polynomial.derivative ψ = -(Polynomial.C N * ψ)) : ψ = 0 := by sorry
