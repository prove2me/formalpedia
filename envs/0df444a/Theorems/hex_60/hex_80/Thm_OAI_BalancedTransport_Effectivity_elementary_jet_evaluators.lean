-- Prove2me | Theorems.hex_60.hex_80.Thm_OAI_BalancedTransport_Effectivity_elementary_jet_evaluators
-- name    : OAI.BalancedTransport.Effectivity.elementary_jet_evaluators
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T05:01:43.696307+00:00
-- url     : https://prove2.me/theorems/6080f442-bc06-49da-8e2d-4413a6d09846
-- title:
--   Computable jets of an elementary field with computable rational parameters
-- statement:
--   Let $v(p)$ be a parametrized velocity whose components are elementary in $(t,x,p)\in\mathbb R^{4+d}$, with each $v(p)$ jointly smooth. Let $\kappa:\mathbb N\to\mathbb Q^d$ be computable with $|\kappa(m)_i|\le C$. Then there are computable $E$ and $b$ such that, for all codes $m$, multi-indices $a$, rational points $(t,x)$ and $n\in\mathbb N$:
--   $$
--   \bigl|E(m,a,(t,x),n)-\partial^a v(\kappa(m))(t,x)\bigr|\le2^{-n}\quad\text{if }|t|\le1 .
--   $$
--   Moreover $|\partial^av(\kappa(m))(t,x)|\le b(a,S)$ whenever $|t|\le1$ and $|x|\le S$.
--
--   This is the algorithmic core of effectivity: one period of the velocity can be evaluated and bounded from the machine's code.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/MathematicalPhysics/NavierStokes/BalancedTransport/EffectiveGluing.lean#L145-L217

import Mathlib
import Definitions.hex_24.hex_5e.Def_BalancedThreeStack
import Definitions.hex_2b.hex_cf.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_FlatBounds
import Definitions.hex_72.hex_9d.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveArithmetic
import Definitions.hex_c2.hex_e0.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RationalAlgorithms
import Definitions.hex_d6.hex_3a.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveExp
import Definitions.hex_66.hex_4e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RecorderRules
import Definitions.hex_fe.hex_9e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_PrefixCoding
import Definitions.hex_f0.hex_d4.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_BoxCoding
import Definitions.hex_b2.hex_18.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Work
import Definitions.hex_23.hex_43.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_TimeRegularity
import Definitions.hex_2a.hex_63.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_FieldBounds
import Definitions.hex_1d.hex_b4.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_CompactFamilies
import Definitions.hex_93.hex_f1.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_ResidualRegularity
import Definitions.hex_7d.hex_ed.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RhoAlgorithms
import Definitions.hex_ed.hex_de.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveLog
import Definitions.hex_b8.hex_1b.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericPrograms
import Definitions.hex_6b.hex_20.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_ComputabilityRules
import Definitions.hex_17.hex_b0.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_MachineRecursion
import Definitions.hex_23.hex_96.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_FiniteSimulator
import Definitions.hex_46.hex_f6.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_UniversalInput
import Definitions.hex_50.hex_45.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericBounds
import Definitions.hex_62.hex_61.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericEvaluation
import Definitions.hex_97.hex_cc.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericDifferentiation
import Definitions.hex_1c.hex_4c.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericScopes
import Definitions.hex_be.hex_f6.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericJets
import Definitions.hex_bf.hex_d5.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_NumericAlgebra
import Definitions.hex_54.hex_c7.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Elementary
import Definitions.hex_71.hex_72.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EnergyCurve
import Definitions.hex_48.hex_07.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Sobolev
import Definitions.hex_da.hex_26.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EnergySlice
import Definitions.hex_8e.hex_5c.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Loading
import Definitions.hex_9a.hex_0d.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Periodic
import Definitions.hex_51.hex_4a.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Motion
import Definitions.hex_ca.hex_79.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Parking
import Definitions.hex_24.hex_5d.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Deformation
import Definitions.hex_0a.hex_7e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_ElementaryMotion
import Definitions.hex_71.hex_1f.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_ElementaryCalculus
import Definitions.hex_71.hex_02.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_RecorderSimulation
import Definitions.hex_b9.hex_84.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_MachineHalting
import Definitions.hex_89.hex_9e.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_Bridge
import Definitions.hex_e4.hex_b0.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_MotionField
import Definitions.hex_7f.hex_c4.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_CompiledGeometry
import Definitions.hex_f3.hex_bd.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_ElementaryJets
import Definitions.hex_f0.hex_54.Def_OAI_MathematicalPhysics_NavierStokes_BalancedTransport_EffectiveGluing

open OAI OAI.BalancedTransport OAI.BalancedTransport.Effectivity
open BalancedTransport.Geometry Set Filter
open scoped Topology

theorem OAI.BalancedTransport.Effectivity.elementary_jet_evaluators {d : ℕ} {v : (Fin d → ℝ) → Velocity}
    (hv : ElementaryField v) (hs : ∀ p, JointSmooth (v p))
    {κ : ℕ → Fin d → ℚ} (hκ : Computable κ) (C : ℕ)
    (hC : ∀ n i, |(κ n i : ℝ)| ≤ C) :
    ∃ E : (ℕ × MultiIndex × RationalPoint × ℕ) → Fin 3 → ℚ,
    ∃ b : MultiIndex × ℕ → ℕ,
      Computable E ∧ Computable b ∧
      (∀ m a z n, |(z.1 : ℝ)| ≤ 1 → ∀ i,
        |(E (m,a,z,n) i : ℝ) - fullMixedD a (v (fun j => (κ m j : ℝ)))
          z.1 (rationalSpace z.2) i| ≤ error n) ∧
      (∀ m a t x (S : ℕ), |t| ≤ 1 → ‖x‖ ≤ (S : ℝ) →
        ‖fullMixedD a (v (fun j => (κ m j : ℝ))) t x‖ ≤ (b (a,S) : ℝ)) := by sorry
