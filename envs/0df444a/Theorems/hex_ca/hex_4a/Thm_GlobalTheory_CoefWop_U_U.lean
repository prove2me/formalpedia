-- Prove2me | Theorems.hex_ca.hex_4a.Thm_GlobalTheory_CoefWop_U_U
-- name    : GlobalTheory.CoefWop.U_U
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T21:48:43.100411+00:00
-- url     : https://prove2.me/theorems/ca4a2050-a9f9-5a5c-bc1e-f47e438d0248
-- title:
--   Coef Wop: U U
-- statement:
--   The Coef Wop construction uses the U U property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CoefInWeilOperatorTranslateAlgebraic.lean#L23-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CoefInWeilOperatorTranslateAlgebraic.lean#L23-L31

import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_1b.hex_aa.Def_Formalism_LocalToGlobal_KernelLattices_DeterminantCokernelCount_CokernelIndexFactors_StatementB
import Definitions.hex_ba.hex_71.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_CoefInWeilOperatorTranslateAlgebraic
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.BasicNotions Classical Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.L2.Ker
open GlobalTheory GlobalTheory.CoefWop

theorem GlobalTheory.CoefWop.U_U (D : D7) (T : Tor D) {N N' : ℕ} (y t : VC D N N') (F : VC D N N' → ℂ) (z : VC D N N') :
    U D T y (U D T t F) z
      = Complex.exp (-(Real.pi : ℂ) * ((Hf D T y t - Hf D T t y) / 2)) * U D T (y + t) F z := by sorry
