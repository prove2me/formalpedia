-- Prove2me | Theorems.hex_94.hex_a3.Thm_GlobalTheory_HeightOneHom_eq_algebraMap_counit_of_cotMap_eq_zero
-- name    : GlobalTheory.HeightOneHom.eq_algebraMap_counit_of_cotMap_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T02:18:34.591736+00:00
-- url     : https://prove2.me/theorems/94a3cfa6-2692-5265-bbd6-de61c0cde236
-- title:
--   Height One Hom: eq algebra Map counit of cot Map eq zero
-- statement:
--   The Height One Hom construction uses the eq algebra Map counit of cot Map eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqCounitOfHeightOneCotangentPullbackZero.lean#L27-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EqCounitOfHeightOneCotangentPullbackZero.lean#L27-L64

import Mathlib
import Definitions.hex_37.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_RedSurjective
import Definitions.hex_89.hex_69.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerEqRangeOfRangeEqKer
import Definitions.hex_d9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FrobKerIdealLeAugIdeal
import Definitions.hex_7e.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CartierDualHeightOneAdjoinPrimitiveEqTop
import Definitions.hex_ca.hex_ef.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqCounitOfHeightOneCotangentPullbackZero
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory TensorProduct Coalgebra Bialgebra GlobalTheory GlobalTheory.PDiv GlobalTheory.PDivGroup GlobalTheory.Dieu
open GlobalTheory GlobalTheory.HeightOneHom

theorem GlobalTheory.HeightOneHom.eq_algebraMap_counit_of_cotMap_eq_zero : ∀ (p : ℕ) [Fact p.Prime] (k : Type) [Field k]
    [CharP k p] (C : Type) [CommRing C] [HopfAlgebra k C] [IsCocomm k C] [Module.Finite k C]
    (D : Type) [CommRing D] [HopfAlgebra k D] [IsCocomm k D] [Module.Finite k D]
    (f : D →ₐc[k] C), (∀ a ∈ augIdeal k C, a ^ p = 0) → cotMap f = 0 →
    ∀ d, f d = algebraMap k C (counit (R := k) d) := by sorry
