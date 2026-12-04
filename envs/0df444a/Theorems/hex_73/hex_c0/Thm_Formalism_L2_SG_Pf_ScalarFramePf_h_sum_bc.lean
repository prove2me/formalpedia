-- Prove2me | Theorems.hex_73.hex_c0.Thm_Formalism_L2_SG_Pf_ScalarFramePf_h_sum_bc
-- name    : Formalism.L2.SG.Pf.ScalarFramePf.h_sum_bc
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T23:37:53.638313+00:00
-- url     : https://prove2.me/theorems/73c0e64a-1270-5791-bc7a-144608f5b629
-- title:
--   Scalar Frame Pf: h sum bc
-- statement:
--   The Scalar Frame Pf construction uses the h sum bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfB.lean#L81-L102
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfB.lean#L81-L102

import Mathlib
import Definitions.hex_e5.hex_c4.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfA
import Definitions.hex_2b.hex_c3.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_ClosedLocalOrbits_GaugeLatticeShifts_ScalarFramePfB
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
variable {D : D7} (Z : LocDat D) (p : PlF D)

theorem Formalism.L2.SG.Pf.ScalarFramePf.h_sum_bc {ι : Type} [Fintype ι] (a b : ι → (D.s.atP p).Ep) (x y : ι → (VS D).V) :
    (locH Z p).h (∑ i, a i • baseChange₂ D p (x i)) (∑ j, b j • baseChange₂ D p (y j)) =
      ∑ i, ∑ j, a i * (Z.M p).L.cj (b j) * (D.s.atP p).ιE (brS (VS D) (x i) (y j)) := by sorry
