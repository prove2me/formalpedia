-- Prove2me | Theorems.hex_a9.hex_51.Thm_Formalism_L2_SG_Pf_NcReal_JX_NOf_Alg_parseval
-- name    : Formalism.L2.SG.Pf.NcReal.JX.NOf.Alg.parseval
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T04:37:24.861978+00:00
-- url     : https://prove2.me/theorems/a9514e9d-d11b-5172-881d-afd767a303f9
-- title:
--   Alg: parseval
-- statement:
--   The Alg construction uses the parseval property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NOfibAlg.lean#L98-L106
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/CokernelGLCounts/RankPointCounts/DualFamilyCounting/NOfibAlg.lean#L98-L106

import Mathlib
import Definitions.hex_1e.hex_ce.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibCut
import Definitions.hex_1a.hex_91.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_CokernelGLCounts_RankPointCounts_DualFamilyCounting_NOfibAlg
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
open NumberField Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.L2.SG.HidaSetting Matrix
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.NcReal Formalism.L2.SG.Pf.NcReal.JX Formalism.L2.SG.Pf.NcReal.JX.NOf
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open Formalism.L2.SG.Pf.NcReal.JX.NOf.Alg
variable {D : D7} (X : HidaSetting D)

theorem Formalism.L2.SG.Pf.NcReal.JX.NOf.Alg.parseval (y y' : (VS D).V) :
    (VS D).hT y y' = ∑ d, star ((VS D).hT (X.fY d) y) * (VS D).hT (X.eX d) y' +
      ∑ d, star ((VS D).hT (X.eX d) y) * (VS D).hT (X.fY d) y' + (VS D).hT (pW X y) (pW X y') := by sorry
