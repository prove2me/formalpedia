-- Prove2me | Theorems.hex_5a.hex_8a.Thm_Formalism_IndefR_Tow_OrbStPf_uh_mul
-- name    : Formalism.IndefR.Tow.OrbStPf.uh_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:27:32.086892+00:00
-- url     : https://prove2.me/theorems/5a8a54a1-e762-561d-aacd-ed408a7457d8
-- title:
--   Orb St Pf: uh mul
-- statement:
--   The Orb St Pf construction uses the uh mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/OrbStPf.lean#L47-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/OrbStPf.lean#L47-L55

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

theorem Formalism.IndefR.Tow.OrbStPf.uh_mul {n : ℕ} (G g h : Matrix (Fin n) (Fin n) ℂ) (hg : g ∈ Formalism.QuantumDeterminants.UH G) (hh : h ∈ Formalism.QuantumDeterminants.UH G) :
    g * h ∈ Formalism.QuantumDeterminants.UH G := by sorry
