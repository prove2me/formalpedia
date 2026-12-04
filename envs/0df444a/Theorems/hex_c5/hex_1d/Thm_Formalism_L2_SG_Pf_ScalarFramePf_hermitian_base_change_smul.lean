-- Prove2me | Theorems.hex_c5.hex_1d.Thm_Formalism_L2_SG_Pf_ScalarFramePf_hermitian_base_change_smul
-- name    : Formalism.L2.SG.Pf.ScalarFramePf.hermitian_base_change_smul
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T21:03:46.623408+00:00
-- url     : https://prove2.me/theorems/c51d8a36-0fc5-535d-bcce-7751883d5368
-- title:
--   Scalar Frame Pf: hermitian base change smul
-- statement:
--   The Scalar Frame Pf construction uses the hermitian base change smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfD.lean#L51-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfD.lean#L51-L54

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

theorem Formalism.L2.SG.Pf.ScalarFramePf.hermitian_base_change_smul (a : (D.s.atP p).Ep) (x y : (VS D).V) :
    (locH Z p).h (a • baseChange₂ D p x) (baseChange₂ D p y) = a * (D.s.atP p).ιE (brS (VS D) x y) := by sorry
