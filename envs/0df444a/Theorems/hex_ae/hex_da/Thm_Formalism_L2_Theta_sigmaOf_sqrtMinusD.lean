-- Prove2me | Theorems.hex_ae.hex_da.Thm_Formalism_L2_Theta_sigmaOf_sqrtMinusD
-- name    : Formalism.L2.Theta.sigmaOf_sqrtMinusD
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:53:21.679054+00:00
-- url     : https://prove2.me/theorems/aeda256a-e40b-5473-8159-bf2da902d71d
-- title:
--   Theta: sigma Of sqrt Minus D
-- statement:
--   The Theta construction uses the sigma Of sqrt Minus D property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/LemmasSign.lean#L10-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/LemmasSign.lean#L10-L19

import Definitions.hex_6e.hex_d9.Def_Formalism_LocalToGlobal_BesselHermitianTheta_IsAutFunDef
import Definitions.hex_2d.hex_e1.Def_Formalism_FrobeniusOrbits_RealSubfieldLeCompositum
import Definitions.hex_ab.hex_13.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasSign
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH
open Formalism Formalism.L2 Formalism.L2.Theta

theorem Formalism.L2.Theta.sigmaOf_sqrtMinusD (D : D7) (g : D.R.GG) (hg : g ∈ D.R.Psi) :
    D.host.sigmaOf g D.host.sqrtMinusD = D.host.sqrtMinusD := by sorry
