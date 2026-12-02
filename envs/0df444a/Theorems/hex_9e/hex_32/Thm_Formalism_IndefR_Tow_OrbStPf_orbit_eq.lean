-- Prove2me | Theorems.hex_9e.hex_32.Thm_Formalism_IndefR_Tow_OrbStPf_orbit_eq
-- name    : Formalism.IndefR.Tow.OrbStPf.orbit_eq
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T18:04:12.48943+00:00
-- url     : https://prove2.me/theorems/9e3261fa-f757-54c1-83e4-cc7eec638f19
-- title:
--   Orb St Pf: orbit eq
-- statement:
--   The Orb St Pf construction uses the orbit eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/OrbStPf.lean#L114-L123
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/SobolevIteration/OrbStPf.lean#L114-L123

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
variable {D : D7} {V : HSp D} {S : D.what₂.Tau → SPar}
open Classical

theorem Formalism.IndefR.Tow.OrbStPf.orbit_eq (θ : InfFam D) (M : DSModel V S) (J : Set (GA D V)) (χ : GA D V → ℂ) (T : MMap M)
    (hT : IsMultMap θ M J χ T) (τ : D.what₂.Tau) (X : Matrix (Fin V.rank) (Fin V.rank) ℂ) (hX : X ∈ lieAt V τ)
    (v : M.Vec) (t : ℝ) (hs : M.rep τ (NormedSpace.exp (t • X)) (v τ) ∈ M.sm τ) (x : GA D V) :
    T v (x * oneP θ V τ X t) = T (Function.update v τ ⟨_, hs⟩) x := by sorry
