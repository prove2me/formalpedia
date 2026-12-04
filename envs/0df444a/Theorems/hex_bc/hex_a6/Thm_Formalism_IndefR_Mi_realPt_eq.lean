-- Prove2me | Theorems.hex_bc.hex_a6.Thm_Formalism_IndefR_Mi_realPt_eq
-- name    : Formalism.IndefR.Mi.realPt_eq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:15:31.235485+00:00
-- url     : https://prove2.me/theorems/bca6fd3f-b459-5ff4-a9a0-a86c1c0d619f
-- title:
--   Mi: real Pt eq
-- statement:
--   The Mi construction uses the real Pt eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RealSeparation/RealPtExHolds.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/RealSeparation/RealPtExHolds.lean#L41-L42

import Definitions.hex_90.hex_11.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_IsRealPtO
import Definitions.hex_c3.hex_09.Def_Formalism_LocalToGlobal_IndefiniteReal_FockTheta_ConjPurelyImaginaryGenerator
import Definitions.hex_3f.hex_52.Def_Formalism_LocalToGlobal_IndefiniteReal_RealSeparation_RealPtExHolds
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Fock.DRho Matrix
open Formalism Formalism.IndefR Formalism.IndefR.Mi
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.Mi.realPt_eq {θ : InfFam D} (hθ : IsInfFam θ) {m n : ℕ} (z : RPt D m n) : realPt θ z = Lb D m n z := by sorry
