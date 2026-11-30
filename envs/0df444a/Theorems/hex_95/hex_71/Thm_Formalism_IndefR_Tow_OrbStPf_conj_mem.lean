-- Prove2me | Theorems.hex_95.hex_71.Thm_Formalism_IndefR_Tow_OrbStPf_conj_mem
-- name    : Formalism.IndefR.Tow.OrbStPf.conj_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T16:59:12.927765+00:00
-- url     : https://prove2.me/theorems/9571372e-beec-5b4d-a868-0c143d603eed
-- title:
--   Orb St Pf: conj mem
-- statement:
--   The Orb St Pf construction uses the conj mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/OrbStPf.lean#L14-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/OrbStPf.lean#L14-L23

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

theorem Formalism.IndefR.Tow.OrbStPf.conj_mem {n : ℕ} (J G fr g : Matrix (Fin n) (Fin n) ℂ) (hfr : IsUnit fr) (hJ : frᴴ * J * fr = G)
    (hg : gᴴ * G * g = G) : (fr * g * fr⁻¹)ᴴ * J * (fr * g * fr⁻¹) = J := by sorry
