-- Prove2me | Theorems.hex_95.hex_55.Thm_Formalism_H_norm_exp_two_pi_I_mul
-- name    : Formalism.H.norm_exp_two_pi_I_mul
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-24T06:22:46.951833+00:00
-- url     : https://prove2.me/theorems/95552467-e997-41df-9e4e-8f906d3dc37b
-- title:
--   H: norm exp two pi I mul
-- statement:
--   The H construction uses the norm exp two pi I mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LatticeTheta/LatticeThetaProofs/Assembly.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LatticeTheta/LatticeThetaProofs/Assembly.lean#L13-L16

import Definitions.hex_7a.hex_5c.Def_Formalism_LatticeTheta_LatticeSummableDecay
import Definitions.hex_0d.hex_d7.Def_Formalism_LatticeTheta_LatticeThetaProofs_Assembly
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Filter Asymptotics Complex
open scoped FourierTransform RealInnerProductSpace SchwartzMap
noncomputable section
open Formalism Formalism.H
variable {V : Type*} [NormedAddCommGroup V] [InnerProductSpace ℝ V] [FiniteDimensional ℝ V]
  [MeasurableSpace V] [BorelSpace V]

theorem Formalism.H.norm_exp_two_pi_I_mul (r : ℝ) : ‖Complex.exp (2 * Real.pi * Complex.I * (r : ℂ))‖ = 1 := by sorry
