-- Prove2me | Theorems.hex_bf.hex_1b.Thm_Formalism_L2_Theta_isAutFunSm_const
-- name    : Formalism.L2.Theta.isAutFunSm_const
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:24:42.725418+00:00
-- url     : https://prove2.me/theorems/bf1b6703-df04-5965-abb4-7a80ff7e0061
-- title:
--   Theta: is Aut Fun Sm const
-- statement:
--   The Theta construction uses the is Aut Fun Sm const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/Lemmas.lean#L61-L78
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/Lemmas.lean#L61-L78

import Definitions.hex_bb.hex_5f.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedSmooth
import Definitions.hex_c7.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_Lemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}
variable (θ : D.what₂.Tau → (Ainf D.host.F ⊗[D.host.F] D.host.E →+* ℂ)) (V : HSp D)

theorem Formalism.L2.Theta.isAutFunSm_const (c : ℂ) : IsAutFunSm θ V (fun _ => c) := by sorry
