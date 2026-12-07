-- Prove2me | Theorems.hex_74.hex_e5.Thm_GlobalTheory_T_adeleComponentAtFinitePlace_integral_mem_localTensor
-- name    : GlobalTheory.T.adeleComponentAtFinitePlace_integral_mem_localTensor
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-07T21:36:04.470477+00:00
-- url     : https://prove2.me/theorems/74e55619-cfe9-5527-8dd1-8243afea27ce
-- title:
--   T: adele Component At Finite Place integral mem local Tensor
-- statement:
--   The T construction uses the adele Component At Finite Place integral mem local Tensor property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdeleComponentAtFinitePlaceIntegralMemLocalTensoStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdeleComponentAtFinitePlaceIntegralMemLocalTensoStatement.lean#L8-L9

import Mathlib
import Definitions.hex_15.hex_97.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdeleComponentAtFinitePlaceIntegralMemLocalTenso
import Mathlib
import Definitions.hex_e3.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SigV
import Definitions.hex_19.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdeleComponentAtFinitePlaceIntegralMemLocalTensoStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.FinPl IsDedekindDomain NumberField GlobalTheory.FixedUnitNorm
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adeleComponentAtFinitePlace_integral_mem_localTensor : ∀ (D : D7) (v : Pl D) (a : AE D), a ∈ intAt D (· = v) → compAt D v a ∈ intV D v := by sorry
