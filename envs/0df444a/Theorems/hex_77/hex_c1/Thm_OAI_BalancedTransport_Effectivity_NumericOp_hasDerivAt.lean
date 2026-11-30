-- Prove2me | Theorems.hex_77.hex_c1.Thm_OAI_BalancedTransport_Effectivity_NumericOp_hasDerivAt
-- name    : OAI.BalancedTransport.Effectivity.NumericOp.hasDerivAt
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-10-19T04:24:42.822892+00:00
-- url     : https://prove2.me/theorems/77c1a6a5-a5b2-4c15-954b-09828508aaa7
-- title:
--   Chain rule for one numeric operation along a coordinate line
-- statement:
--   A numeric operation is one step of a straight-line program. Reading registers $s_a,s_b$ of a register list $s$ and parameters $q\in\mathbb Q$ and $a,b\in\mathbb N$, it produces one of: $q$, a coordinate $x_a$, $s_a+s_b$, $s_as_b$, $-s_a$, $s_a^{-1}$ (valid only when $s_a\ge\frac1{b+1}$), $\rho^{(a)}(s_b)$ with $\rho(x)=e^{-1/x}$, $e^{s_a}$, or $\log q$. Let $t\mapsto x(t)\in\mathbb R^d$ have derivative $e_k$ (the $k$-th unit vector) at $t$. Let $t\mapsto s(t)$ be register lists whose entries have derivatives $v_a$ at $t$, and suppose the operation is valid on $s(t)$. Then $t\mapsto y(t)$, the real value of the operation at $(x(t),s(t))$, has a derivative at $t$, given by the forward-mode rule
--   $$
--   y'(t)=\mathrm{diff}_k\bigl(s(t),v\bigr).
--   $$
--   The rule gives $0$ for literals and logarithms, $[a=k]$ for coordinates, $v_a+v_b$, $v_as_b+s_av_b$, $-v_a$, $-v_as_a^{-2}$, $\rho^{(a+1)}(s_b)v_b$ and $e^{s_a}v_a$.
--
--   These are the rules used to transform programs into programs for their partial derivatives.
-- source:
--   https://github.com/openai/math/blob/1581d4cbdd69a0faf34b2089614fe2a814316a6a/lean/OAI/MathematicalPhysics/NavierStokes/BalancedTransport/NumericDifferentiation.lean#L23-L42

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

open OAI OAI.BalancedTransport OAI.BalancedTransport.Effectivity OAI.BalancedTransport.Effectivity.NumericOp
variable (d : ℕ) [NeZero d]

theorem OAI.BalancedTransport.Effectivity.NumericOp.hasDerivAt (k : Fin d) (o : NumericOp) (x : ℝ → Fin d → ℝ)
    (s : ℝ → List ℝ) (v : ℕ → ℝ) (t : ℝ)
    (hx : ∀ i, HasDerivAt (fun t => x t i) (if i = k then 1 else 0) t)
    (hs : ∀ a, HasDerivAt (fun t => (s t).getD a 0) (v a) t)
    (hv : o.Valid (s t)) :
    HasDerivAt (fun t => o.real d (x t) (s t))
      (o.differential d k (fun a => (s t).getD a 0) v) t := by sorry
