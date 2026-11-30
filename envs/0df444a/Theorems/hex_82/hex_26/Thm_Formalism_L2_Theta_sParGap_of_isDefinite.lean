-- Prove2me | Theorems.hex_82.hex_26.Thm_Formalism_L2_Theta_sParGap_of_isDefinite
-- name    : Formalism.L2.Theta.sParGap_of_isDefinite
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:29:54.499249+00:00
-- url     : https://prove2.me/theorems/822657e5-45c7-5aec-8779-6baaee339f2c
-- title:
--   Theta: s Par Gap of is Definite
-- statement:
--   The Theta construction uses the s Par Gap of is Definite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/TiedDef.lean#L37-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/BesselHermitianTheta/TiedDef.lean#L37-L42

import Definitions.hex_0c.hex_31.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedType
import Definitions.hex_64.hex_3e.Def_Formalism_LocalToGlobal_BesselHermitianTheta_TiedDef
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S MeasureTheory Matrix
open scoped TensorProduct
open Formalism Formalism.L2 Formalism.L2.Theta
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} {X : ThetaX D}

theorem Formalism.L2.Theta.sParGap_of_isDefinite {V : HSp D} (hd : V.IsDefinite) (P : D.what₂.Tau → SPar) :
    ∀ τ, SParGap V.rank (V.sig (tauE D τ)).1 (V.sig (tauE D τ)).2 (P τ) := by sorry
