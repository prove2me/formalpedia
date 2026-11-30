-- Prove2me | Theorems.hex_d6.hex_a5.Thm_Formalism_L2_Th1_H_Inh_mem7
-- name    : Formalism.L2.Th1.H.Inh.mem7
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T12:07:03.111319+00:00
-- url     : https://prove2.me/theorems/d6a5fb62-44db-591d-a7d2-2d0b0924b968
-- title:
--   Inh: mem7
-- statement:
--   The Inh construction uses the mem7 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/CayleyGaussianIntegralsCongrFact.lean#L59-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/TorsionIntegrality/QuadraticSemicharacters/CayleyGaussianIntegrals/CayleyGaussianIntegralsCongrFact.lean#L59-L61

import Definitions.hex_32.hex_46.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_QuadraticSemicharactersFactTer
import Definitions.hex_7c.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyGaussianIntegralsCongrFact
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

theorem Formalism.L2.Th1.H.Inh.mem7 (z : ℂ) : z ∈ L7.lattice ↔ z ∈ (cmPair 1 1 7 one_pos (by norm_num)).lattice := by sorry
