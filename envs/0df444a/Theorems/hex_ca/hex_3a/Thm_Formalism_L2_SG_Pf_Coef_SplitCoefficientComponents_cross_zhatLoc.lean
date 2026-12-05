-- Prove2me | Theorems.hex_ca.hex_3a.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_cross_zhatLoc
-- name    : Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.cross_zhatLoc
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T14:41:10.590371+00:00
-- url     : https://prove2.me/theorems/ca3a73c3-7e78-5dc9-8b1b-17c8fcce42b4
-- title:
--   Split Coefficient Components: cross zhat Loc
-- statement:
--   The Split Coefficient Components construction uses the cross zhat Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DetEqLeadMinorE.lean#L37-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DetEqLeadMinorE.lean#L37-L43

import Mathlib
import Definitions.hex_cb.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CjTFromBlocks
import Definitions.hex_44.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DetEqLeadMinorE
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal Formalism.L2.SG.Pf.PCount
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)

theorem Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.cross_zhatLoc (p : PlF D) {Z Z' : MatZ D} (h : Cross Z Z') :
    Cross (ZhatLoc M δ p Z) (ZhatLoc M δ p Z') := by sorry
