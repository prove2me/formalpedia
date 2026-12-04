-- Prove2me | Theorems.hex_af.hex_59.Thm_Formalism_L2_SG_Pf_Coef_SplitCoefficientComponents_gDiag_corner
-- name    : Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.gDiag_corner
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:57:01.477044+00:00
-- url     : https://prove2.me/theorems/af598d52-af7a-5f34-939e-49612efad3e3
-- title:
--   Split Coefficient Components: g Diag corner
-- statement:
--   The Split Coefficient Components construction uses the g Diag corner property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CornerRight.lean#L44-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/CornerRight.lean#L44-L51

import Mathlib
import Definitions.hex_44.hex_97.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DetEqLeadMinorE
import Definitions.hex_f0.hex_ee.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_CornerRight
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
variable {D : D7} (δ : ∀ p : PlF D, (D.s.atP p).Fp) (M : ∀ p : PlF D, Loc.Model (D.s.atP p).Fp (D.s.atP p).Ep)

theorem Formalism.L2.SG.Pf.Coef.SplitCoefficientComponents.gDiag_corner (p : PlF D) (T : D.host.E) :
    gDiag δ M p T = cornerM (frFac δ p (Fin.last D.R.rS) * (M p).L.cj (frFac δ p (Fin.last D.R.rS)) *
      (D.s.atP p).ιE (-T)) := by sorry
