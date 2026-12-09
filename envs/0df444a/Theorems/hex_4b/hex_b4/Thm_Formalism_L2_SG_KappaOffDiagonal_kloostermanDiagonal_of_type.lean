-- Prove2me | Theorems.hex_4b.hex_b4.Thm_Formalism_L2_SG_KappaOffDiagonal_kloostermanDiagonal_of_type
-- name    : Formalism.L2.SG.KappaOffDiagonal.kloostermanDiagonal_of_type
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-09T00:08:51.181477+00:00
-- url     : https://prove2.me/theorems/4bb44d0e-4fce-59a7-8093-9d2aa58fb2bc
-- title:
--   Kappa Off Diagonal: kloosterman Diagonal of type
-- statement:
--   The Kappa Off Diagonal construction uses the kloosterman Diagonal of type property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/KloostermanDiagonalOfType.lean#L13-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/KloostermanDiagonalOfType.lean#L13-L15

import Mathlib
import Definitions.hex_12.hex_a1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KloostermanDiagonalOfConditions
import Definitions.hex_42.hex_c2.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CovolumeSpans
import Definitions.hex_d7.hex_d3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_RelevantSetZeroGNotIdentity
import Definitions.hex_f8.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_IsIdentityOfEqualFlags
import Definitions.hex_1b.hex_19.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_MainEqHolds
import Definitions.hex_3a.hex_05.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedVolumeStatements_FullExistsTiedHolds
import Definitions.hex_b1.hex_fb.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_KloostermanDiagonalOfType
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.KappaOffDiagonal

theorem Formalism.L2.SG.KappaOffDiagonal.kloostermanDiagonal_of_type (hTy : TypeC) : Formalism.L2.SG.RowsConc.KppDiagC := by sorry
