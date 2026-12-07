-- Prove2me | Theorems.hex_a0.hex_7c.Thm_GlobalTheory_TraceDenom_exists_nat_mul_isIntegral
-- name    : GlobalTheory.TraceDenom.exists_nat_mul_isIntegral
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T09:01:40.418598+00:00
-- url     : https://prove2.me/theorems/a07c022f-e295-5d0e-bc4b-bc46fe317ae9
-- title:
--   Trace Denom: exists nat mul is Integral
-- statement:
--   The Trace Denom construction uses the exists nat mul is Integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianDualLatticeDenominator.lean#L16-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HermitianDualLatticeDenominator.lean#L16-L37

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_c1.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TraceDualLatticeBoundedDenominator
import Definitions.hex_51.hex_0d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HermitianDualLatticeDenominator
import Theorems.hex_cc.hex_c7.Thm_P2M_GlobalTheory_ExistsNatMulIsIntegral__exists_nat_mul_isIntegral_373366b61ebd

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.TraceDenom

theorem GlobalTheory.TraceDenom.exists_nat_mul_isIntegral {E : Type} [Field E] [NumberField E] {ι : Type} [Fintype ι]
    (f : ι → E) : ∃ m : ℕ, 0 < m ∧ ∀ i, IsIntegral ℤ ((m : E) * f i) := by sorry
