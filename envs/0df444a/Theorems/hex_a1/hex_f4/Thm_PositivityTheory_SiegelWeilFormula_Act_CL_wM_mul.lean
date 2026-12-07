-- Prove2me | Theorems.hex_a1.hex_f4.Thm_PositivityTheory_SiegelWeilFormula_Act_CL_wM_mul
-- name    : PositivityTheory.SiegelWeilFormula.Act.CL.wM_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-07T02:01:40.45692+00:00
-- url     : https://prove2.me/theorems/a1f44007-2a44-585c-9ba5-e69ea86a9ef1
-- title:
--   CL: w M mul
-- statement:
--   The CL construction uses the w M mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/DMEqDiag.lean#L41-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/SiegelWeilActions/DMEqDiag.lean#L41-L46

import Definitions.hex_a6.hex_c9.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_FrameDil
import Definitions.hex_a5.hex_ab.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_SiegelWeilActions_DMEqDiag
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Act PositivityTheory.SiegelWeilFormula.Act.CL
variable {R : Type} [CommRing R] {n : ℕ} (i₀ : Fin n)

theorem PositivityTheory.SiegelWeilFormula.Act.CL.wM_mul (a b a' b' : R) (h1 : a * b' = 1) (h2 : b * a' = 1) : wM i₀ a b * wM i₀ a' b' = 1 := by sorry
