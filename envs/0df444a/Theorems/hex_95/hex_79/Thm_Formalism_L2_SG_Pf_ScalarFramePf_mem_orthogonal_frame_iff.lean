-- Prove2me | Theorems.hex_95.hex_79.Thm_Formalism_L2_SG_Pf_ScalarFramePf_mem_orthogonal_frame_iff
-- name    : Formalism.L2.SG.Pf.ScalarFramePf.mem_orthogonal_frame_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:00:58.062287+00:00
-- url     : https://prove2.me/theorems/9579a02c-31ba-51e2-a9d3-692bde3db54c
-- title:
--   Scalar Frame Pf: mem orthogonal frame iff
-- statement:
--   The Scalar Frame Pf construction uses the mem orthogonal frame iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfD.lean#L70-L79
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfD.lean#L70-L79

import Mathlib
import Definitions.hex_d6.hex_2b.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfC
import Definitions.hex_54.hex_39.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfD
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
open Formalism Formalism.L2 Formalism.L2.SG Formalism.L2.SG.Pf Formalism.L2.SG.Pf.ScalarFramePf
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions.S Formalism.MainNotions.S.Lat Formalism.MainNotions.S.LocalSplitGroups Formalism.L2.SG.TermLoc ValuativeRel
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (Z : LocDat D) (p : PlF D)

theorem Formalism.L2.SG.Pf.ScalarFramePf.mem_orthogonal_frame_iff (u v : Fin (D.R.rS + 1) → Vp D p) (w : Vp D p) :
    w ∈ (locH Z p).W0 u v ↔ (∀ a, (locH Z p).h w (u a) = 0) ∧ ∀ b, (locH Z p).h w (v b) = 0 := by sorry
