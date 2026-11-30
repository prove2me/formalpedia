-- Prove2me | Theorems.hex_da.hex_9f.Thm_GlobalTheory_DecFrobPow_exists_pow_cong_of_mem
-- name    : GlobalTheory.DecFrobPow.exists_pow_cong_of_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:55:53.140151+00:00
-- url     : https://prove2.me/theorems/da9f5706-7382-539f-9386-d98c2ec24024
-- title:
--   Dec Frob Pow: exists pow cong of mem
-- statement:
--   The Dec Frob Pow construction uses the exists pow cong of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DecompositionGroupActsResiduesFrobeniusPower.lean#L63-L85
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/DecompositionGroupActsResiduesFrobeniusPower.lean#L63-L85

import Mathlib
import Definitions.hex_5f.hex_ee.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsNotCongPow
import Definitions.hex_ed.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPowCharPowEqSelf
import Definitions.hex_cf.hex_89.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_DecompositionGroupActsResiduesFrobeniusPower
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Polynomial Formalism.ConjugateSelfDual ReciprocityTheory.Gal GlobalTheory.WeilDeligne
noncomputable section
open GlobalTheory GlobalTheory.DecFrobPow

theorem GlobalTheory.DecFrobPow.exists_pow_cong_of_mem {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω]
    [IsAlgClosure K Ω] (A : ValuationSubring Ω) {p : ℕ} (hp : p.Prime) (hpA : A.valuation (p : Ω) < 1) :
    ∃ c : ℕ, 0 < c ∧ ∀ z : K, A.valuation (algebraMap K Ω z) ≤ 1 →
      A.valuation ((algebraMap K Ω z) ^ (p ^ c) - algebraMap K Ω z) < 1 := by sorry
