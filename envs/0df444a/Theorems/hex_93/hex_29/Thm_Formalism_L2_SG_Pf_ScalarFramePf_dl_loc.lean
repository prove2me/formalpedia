-- Prove2me | Theorems.hex_93.hex_29.Thm_Formalism_L2_SG_Pf_ScalarFramePf_dl_loc
-- name    : Formalism.L2.SG.Pf.ScalarFramePf.dl_loc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:20:09.107172+00:00
-- url     : https://prove2.me/theorems/9329dbb7-4289-53b2-9097-e569187e0ff9
-- title:
--   Scalar Frame Pf: dl loc
-- statement:
--   The Scalar Frame Pf construction uses the dl loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfA.lean#L187-L202
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfA.lean#L187-L202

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
variable (Z : LocDat D) (p : PlF D)

theorem Formalism.L2.SG.Pf.ScalarFramePf.dl_loc (u v : Fin (D.R.rS + 1) → (VS D).V) (c c' : Fin (D.R.rS + 1) → (D.s.atP p).Ep) (l : ℕ)
    (hl : l ≤ D.R.rS + 1) :
    (locH Z p).Dl (fun a => c a • baseChange₂ D p (u a)) (fun b => c' b • baseChange₂ D p (v b)) l =
      (∏ i : Fin l, (Z.M p).L.cj (c (Fin.castLE hl i))) * (∏ i : Fin l, c' (Fin.castLE hl i)) *
        (D.s.atP p).ιE (GDl u v l) := by sorry
