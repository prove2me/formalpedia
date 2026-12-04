-- Prove2me | Theorems.hex_4b.hex_c4.Thm_Formalism_L2_SG_Pf_NcReal_JX_star_sq2_eq_self
-- name    : Formalism.L2.SG.Pf.NcReal.JX.star_sq2_eq_self
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T23:44:44.488082+00:00
-- url     : https://prove2.me/theorems/4bc4fc0f-a27b-5e8e-88f7-bb3d0e157446
-- title:
--   JX: star sq2 eq self
-- statement:
--   The JX construction uses the star sq2 eq self property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXUni.lean#L20-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NcRealXUni.lean#L20-L21

import Mathlib
import Definitions.hex_6a.hex_08.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealPf
import Definitions.hex_b4.hex_2d.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalJacobianOfDoubleCoset
import Definitions.hex_8e.hex_0c.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NcRealXUni
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX
open Formalism.QuantumDeterminants Formalism.QuantumDeterminants.GBasic

theorem Formalism.L2.SG.Pf.NcReal.JX.star_sq2_eq_self : star sq2 = sq2 := by sorry
