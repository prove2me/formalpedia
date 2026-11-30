-- Prove2me | Theorems.hex_7c.hex_f8.Thm_Formalism_L2_Theta_sympl_actHom
-- name    : Formalism.L2.Theta.sympl_actHom
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:09:15.065069+00:00
-- url     : https://prove2.me/theorems/7cf84a56-fd99-5439-b7fb-37f1f0290d93
-- title:
--   Theta: sympl act Hom
-- statement:
--   The Theta construction uses the sympl act Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/LemmasWeil.lean#L134-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/LemmasWeil.lean#L134-L137

import Definitions.hex_df.hex_82.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedWeil
import Definitions.hex_1e.hex_b7.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasChr
import Definitions.hex_c4.hex_ae.Def_Formalism_LocalToGlobal_BesselHermitianTheta_LemmasWeil
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice MeasureTheory Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.L2.Theta.sympl_actHom (V W : HSp D) (g : GA D V) (h : GA D W) (x y : WA V W) :
    sympl V W (actHom V W g h x) (actHom V W g h y) = sympl V W x y := by sorry
