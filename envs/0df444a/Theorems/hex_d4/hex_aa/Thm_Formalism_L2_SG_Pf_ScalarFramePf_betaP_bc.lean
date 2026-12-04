-- Prove2me | Theorems.hex_d4.hex_aa.Thm_Formalism_L2_SG_Pf_ScalarFramePf_betaP_bc
-- name    : Formalism.L2.SG.Pf.ScalarFramePf.betaP_bc
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T18:31:10.344021+00:00
-- url     : https://prove2.me/theorems/d4aae360-a1a6-5be1-95cd-42f49fec18ff
-- title:
--   Scalar Frame Pf: beta P bc
-- statement:
--   The Scalar Frame Pf construction uses the beta P bc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfB.lean#L51-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/SiegelLatticeTheory/ClosedLocalOrbits/GaugeLatticeShifts/ScalarFramePfB.lean#L51-L55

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

theorem Formalism.L2.SG.Pf.ScalarFramePf.betaP_bc (β : (VS D).V ≃ₗ[D.host.E] (VS D).V) (x : (VS D).V) :
    betaP p β (baseChange₂ D p x) = baseChange₂ D p (β x) := by sorry
