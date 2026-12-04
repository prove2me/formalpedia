-- Prove2me | Theorems.hex_98.hex_6e.Thm_Formalism_L2_SG_Pf_ScalarFramePf_gpart_ne
-- name    : Formalism.L2.SG.Pf.ScalarFramePf.gpart_ne
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:37:42.730395+00:00
-- url     : https://prove2.me/theorems/986ec5a2-f2b8-552a-9ebe-908b59807529
-- title:
--   Scalar Frame Pf: gpart ne
-- statement:
--   The Scalar Frame Pf construction uses the gpart ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfA.lean#L91-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfA.lean#L91-L93

import Mathlib
import Definitions.hex_3d.hex_86.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_TermLoc
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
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
variable {D : D7}

theorem Formalism.L2.SG.Pf.ScalarFramePf.gpart_ne (p : PlF D) : (gpart p : ℚ) ≠ 0 := by sorry
