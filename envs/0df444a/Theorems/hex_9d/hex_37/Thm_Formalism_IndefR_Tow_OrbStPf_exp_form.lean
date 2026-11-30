-- Prove2me | Theorems.hex_9d.hex_37.Thm_Formalism_IndefR_Tow_OrbStPf_exp_form
-- name    : Formalism.IndefR.Tow.OrbStPf.exp_form
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T17:10:34.518935+00:00
-- url     : https://prove2.me/theorems/9d37bd71-ca62-576f-ae0e-f471440c45e8
-- title:
--   Orb St Pf: exp form
-- statement:
--   The Orb St Pf construction uses the exp form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/OrbStPf.lean#L25-L45
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/OrbStPf.lean#L25-L45

import Definitions.hex_b6.hex_88.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_OrbitDerMult
import Definitions.hex_32.hex_3e.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_MemSpanSmoothVec
import Definitions.hex_44.hex_79.Def_Formalism_LocalToGlobal_IndefiniteReal_SobolevIteration_OrbStPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum Formalism.IndefR.Mult MeasureTheory
open scoped ContDiff Matrix Topology
open Asymptotics
open Formalism Formalism.IndefR Formalism.IndefR.Tow Formalism.IndefR.Tow.OrbStPf
attribute [local instance] Formalism.BasicNotions.Host.cmStar

theorem Formalism.IndefR.Tow.OrbStPf.exp_form {n : ℕ} (G X : Matrix (Fin n) (Fin n) ℂ) (hG : IsUnit G)
    (hX : Xᴴ * G + G * X = 0) : (NormedSpace.exp X)ᴴ * G * NormedSpace.exp X = G := by sorry
