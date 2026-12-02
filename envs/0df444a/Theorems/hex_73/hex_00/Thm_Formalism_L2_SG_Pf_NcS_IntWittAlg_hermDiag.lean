-- Prove2me | Theorems.hex_73.hex_00.Thm_Formalism_L2_SG_Pf_NcS_IntWittAlg_hermDiag
-- name    : Formalism.L2.SG.Pf.NcS.IntWittAlg.hermDiag
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-02T18:08:42.674438+00:00
-- url     : https://prove2.me/theorems/7300996b-cd64-5542-9184-28613bf6aeda
-- title:
--   Int Witt Alg: herm Diag
-- statement:
--   The Int Witt Alg construction uses the herm Diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcSIntWittGS.lean#L39-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcSIntWittGS.lean#L39-L158

import Mathlib
import Definitions.hex_29.hex_06.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSIntWittAlg
import Definitions.hex_1e.hex_83.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcSIntWittGS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcS Formalism.L2.SG.Pf.NcS.IntWittAlg
open Matrix Formalism.UG

theorem Formalism.L2.SG.Pf.NcS.IntWittAlg.hermDiag : Formalism.L2.SG.Pf.NcS.IntWittPf.HermDiag := by sorry
