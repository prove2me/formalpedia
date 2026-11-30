-- Prove2me | Theorems.hex_8a.hex_e0.Thm_GlobalTheory_CoefWop_Hf_nsmul
-- name    : GlobalTheory.CoefWop.Hf_nsmul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T21:57:22.347162+00:00
-- url     : https://prove2.me/theorems/8ae01b0c-87f6-5e1a-a390-c90322e04b1f
-- title:
--   Coef Wop: Hf nsmul
-- statement:
--   The Coef Wop construction uses the Hf nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CoefInWeilOperatorTranslateAlgebraic.lean#L16-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/CoefInWeilOperatorTranslateAlgebraic.lean#L16-L21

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

theorem GlobalTheory.CoefWop.Hf_nsmul (D : D7) (T : Tor D) {N N' : ℕ} (a b : ℕ) (y t : VC D N N') :
    Hf D T (a • y) (b • t) = (a * b : ℂ) * Hf D T y t := by sorry
