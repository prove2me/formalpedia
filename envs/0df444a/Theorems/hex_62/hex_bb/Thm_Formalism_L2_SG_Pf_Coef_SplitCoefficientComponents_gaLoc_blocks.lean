-- Prove2me | Theorems.hex_62.hex_bb.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_gaLoc_blocks
-- name    : Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.gaLoc_blocks
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:20:14.660038+00:00
-- url     : https://prove2.me/theorems/62bb38be-3713-5c12-b2c1-451f5d5b2932
-- title:
--   Split Coefficient Components: ga Loc blocks
-- statement:
--   The Split Coefficient Components construction uses the ga Loc blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CjTFromBlocks.lean#L55-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CjTFromBlocks.lean#L55-L67

import Mathlib
import Definitions.hex_aa.hex_de.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_LiftOrbOf
import Definitions.hex_f9.hex_20.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_StabIntPfL
import Definitions.hex_cb.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CjTFromBlocks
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.CntLocal
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.Coef Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents
variable {D : D7} (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)

theorem Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.gaLoc_blocks (hA : ∀ q, Agree δ M q) (p : PlF D) (T T' : D.host.E) (Z : MatZ D) :
    GaLoc M δ p T T' Z = Matrix.fromBlocks (gDiag δ M p T) (ZhatLoc M δ p Z)
      (cjT ((M p).L.cj : (D.s.atP p).Ep →+* (D.s.atP p).Ep) (ZhatLoc M δ p Z)) (gDiag δ M p T') := by sorry
