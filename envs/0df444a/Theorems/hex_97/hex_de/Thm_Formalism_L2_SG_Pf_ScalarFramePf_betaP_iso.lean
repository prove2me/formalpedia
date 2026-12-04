-- Prove2me | Theorems.hex_97.hex_de.Thm_Formalism_L2_SG_Pf_ScalarFramePf_betaP_iso
-- name    : Formalism.L2.SG.Pf.ScalarFramePf.betaP_iso
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:31:03.332608+00:00
-- url     : https://prove2.me/theorems/97de4db7-3ddf-5f46-b4be-78b2ed5417d5
-- title:
--   Scalar Frame Pf: beta P iso
-- statement:
--   The Scalar Frame Pf construction uses the beta P iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfB.lean#L104-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfB.lean#L104-L110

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

theorem Formalism.L2.SG.Pf.ScalarFramePf.betaP_iso (β : (VS D).V ≃ₗ[D.host.E] (VS D).V)
    (hiso : ∀ x y, (VS D).hT (β x) (β y) = (VS D).hT x y) (v w : Vp D p) :
    (locH Z p).h (betaP p β v) (betaP p β w) = (locH Z p).h v w := by sorry
