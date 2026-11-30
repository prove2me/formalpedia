-- Prove2me | Theorems.hex_b6.hex_b0.Thm_Formalism_L2_Th1_H_Inh_fourth_power_standard_lattice
-- name    : Formalism.L2.Th1.H.Inh.fourth_power_standard_lattice
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:07:06.196365+00:00
-- url     : https://prove2.me/theorems/b6b071b8-86a0-5e15-968e-6143573e57aa
-- title:
--   Inh: fourth power standard lattice
-- statement:
--   The Inh construction uses the fourth power standard lattice property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/CayleyGaussianIntegralsCongrFact.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/CayleyGaussianIntegralsCongrFact.lean#L17-L24

import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_7c.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyGaussianIntegralsCongrFact
import Theorems.hex_a5.hex_79.Thm_Formalism_L2_Th1_H_IsQuadFn_pow4

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open Formalism Formalism.L2 Formalism.L2.Th1 Formalism.L2.Th1.H Formalism.L2.Th1.H.Inh
open Formalism.L2.Th1.H
open Formalism.L2.Th1.F (cmPair cmTheta)

theorem Formalism.L2.Th1.H.Inh.fourth_power_standard_lattice (L : PeriodPair) (n : Type) [Fintype n] : pow4 (stdLat L n) = stdLat L (Fin 4 × n) := by sorry
