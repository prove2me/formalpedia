-- Prove2me | Theorems.hex_ad.hex_bd.Thm_GlobalTheory_BZMir_vecMul_eLast
-- name    : GlobalTheory.BZMir.vecMul_eLast
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T05:27:21.674125+00:00
-- url     : https://prove2.me/theorems/adbdb6bc-a6eb-5d4c-a925-26329e8990ac
-- title:
--   BZMir: vec Mul e Last
-- statement:
--   The BZMir construction uses the vec Mul e Last property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/UnipApplyCastSuccLast.lean#L83-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/TemperedRepresentationTheory/MirabolicDerivatives/UnipApplyCastSuccLast.lean#L83-L85

import Mathlib
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_d5.hex_91.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipApplyCastSuccLast
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep
open GlobalTheory GlobalTheory.BZMir
variable (k : Type) [Field k]

theorem GlobalTheory.BZMir.vecMul_eLast (n : ℕ) (M : Matrix (Fin (n + 1)) (Fin (n + 1)) k) : vecMul (eLast k n) M = M (Fin.last n) := by sorry
