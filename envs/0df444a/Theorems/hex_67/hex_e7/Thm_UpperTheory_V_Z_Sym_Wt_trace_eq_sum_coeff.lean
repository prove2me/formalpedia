-- Prove2me | Theorems.hex_67.hex_e7.Thm_UpperTheory_V_Z_Sym_Wt_trace_eq_sum_coeff
-- name    : UpperTheory.V.Z.Sym.Wt.trace_eq_sum_coeff
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T18:11:26.870145+00:00
-- url     : https://prove2.me/theorems/67e79d33-8155-4bfb-8211-ec88e799fce1
-- title:
--   Wt: trace eq sum coeff
-- statement:
--   The Wt construction uses the trace eq sum coeff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/WeightTraceProducts/MemHomogeneousExponentsOneBlock.lean#L11-L60
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/SymmetricPowerTransfer/WeightTraceProducts/MemHomogeneousExponentsOneBlock.lean#L11-L60

import Definitions.hex_9d.hex_05.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_ThFacts
import Definitions.hex_bb.hex_4a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_CoeffScale
import Definitions.hex_f2.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_WeightDeterminantTwists_FinMH
import Definitions.hex_02.hex_29.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_SymmetricPowerTransfer_WeightTraceProducts_MemHomogeneousExponentsOneBlock
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open MvPolynomial
open UpperTheory UpperTheory.V UpperTheory.V.Z UpperTheory.V.Z.Sym UpperTheory.V.Z.Sym.Wt

theorem UpperTheory.V.Z.Sym.Wt.trace_eq_sum_coeff {σ : Type} (V : Submodule ℂ (MvPolynomial σ ℂ)) [FiniteDimensional ℂ V]
    (S : Finset (σ →₀ ℕ)) (hV : ∀ P, P ∈ V ↔ ∀ m ∈ P.support, m ∈ S)
    (f : MvPolynomial σ ℂ →ₗ[ℂ] MvPolynomial σ ℂ) (F : Module.End ℂ V) (hF : ∀ P, (F P).1 = f P.1) :
    LinearMap.trace ℂ V F = ∑ m ∈ S, coeff m (f (monomial m 1)) := by sorry
