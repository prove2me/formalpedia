-- Prove2me | Theorems.hex_b5.hex_5e.Thm_Formalism_L2_SG_Pf_AtPt_blk
-- name    : Formalism.L2.SG.Pf.AtPt.blk
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T07:47:24.383984+00:00
-- url     : https://prove2.me/theorems/b55ed496-186e-5adb-965d-1600f4022f36
-- title:
--   At Pt: blk
-- statement:
--   The At Pt construction uses the blk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L400-L407
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/LocalSplitTypeMixedSecond.lean#L400-L407

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_eb.hex_c7.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_LocalSplitTypeMixedSecond
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical BigOperators
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.AtPt
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {K : Type} [Zero K] {r : ℕ}

theorem Formalism.L2.SG.Pf.AtPt.blk (w : Point K (r + 1)) (a : Fin (r + 1)) :
    pSt w.1 a.val ≤ a.val ∧ a.val + pSig w.1 a.val + 1 = 2 * pSt w.1 a.val + pSz w.1 a.val ∧
      pSt w.1 a.val + pSz w.1 a.val ≤ r + 1 ∧
      (a.val = r → pSt w.1 a.val + pSz w.1 a.val = r + 1) := by sorry
