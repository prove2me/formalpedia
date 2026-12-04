-- Prove2me | Theorems.hex_bc.hex_48.Thm_Formalism_L2_SG_Pf_PointMatrixPhases_sgUpF_mul
-- name    : Formalism.L2.SG.Pf.PointMatrixPhases.sgUpF_mul
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T16:45:02.132618+00:00
-- url     : https://prove2.me/theorems/bc481362-e2b1-584d-af22-c47f8f51b1bc
-- title:
--   Point Matrix Phases: sg Up F mul
-- statement:
--   The Point Matrix Phases construction uses the sg Up F mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PointMatrixPhases.lean#L59-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/PointMatrixPhases.lean#L59-L66

import Mathlib
import Definitions.hex_eb.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PairValPf
import Definitions.hex_4b.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_PointMatrixPhases
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.PointMatrixPhases
open Formalism.MainNotions.S Formalism.L2.SG.Pf
variable {K : Type} [Field K] {N : ℕ}

theorem Formalism.L2.SG.Pf.PointMatrixPhases.sgUpF_mul {A B : Matrix (Fin N) (Fin N) K} (hA : IsUpUni A) (hB : IsUpUni B) :
    sgUpF (A * B) = sgUpF A + sgUpF B := by sorry
