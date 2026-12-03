-- Prove2me | Theorems.hex_92.hex_ff.Thm_GlobalTheory_smul_dualContraction_baseChange
-- name    : GlobalTheory.smul_dualContraction_baseChange
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T02:20:59.284054+00:00
-- url     : https://prove2.me/theorems/92ff1b41-5b3e-4a53-9bae-913bc23e6bd4
-- title:
--   Global Theory: smul dual Contraction base Change
-- statement:
--   The Global Theory construction uses the smul dual Contraction base Change property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L506-L522
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HomogeneousIdeals/BijectiveProdQuotientOfMemAnnihilatorKer.lean#L506-L522

import Mathlib
import Definitions.hex_b8.hex_16.Def_Development_AbelianVarietyTheory_Definitions_ShimuraVarieties_MemPrimitiveTensorsIffIsPrimitiveElem
import Definitions.hex_06.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IsLeftCoactionIffIsCoactionComm
import Definitions.hex_49.hex_78.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_PredMulSumPadicValNatFactorialAddCardLe
import Definitions.hex_cd.hex_32.Def_Development_AbelianVarietyTheory_Proofs_HomogeneousIdeals_BijectiveProdQuotientOfMemAnnihilatorKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open TensorProduct Coalgebra Bialgebra WithConv
open GlobalTheory
open CartierDual
variable {R K H M M' : Type*} [CommRing R] [CommRing K] [Algebra R K] [AddCommGroup M] [Module R M]
  [AddCommGroup M'] [Module R M'] [Module K M'] [IsScalarTower R K M']
variable [Semiring H] [Bialgebra R H] [Module.Finite R H] [Module.Projective R H] [IsCocomm R H]

theorem GlobalTheory.smul_dualContraction_baseChange {ρ : M →ₗ[R] M ⊗[R] H}
    {ρ' : M' →ₗ[K] M' ⊗[K] (K ⊗[R] H)} {j : M →ₗ[R] M'}
    (hj : ∀ m, AlgebraTensorModule.cancelBaseChange R K K M' H (ρ' (j m)) = j.rTensor H (ρ m))
    {Λ : CartierDual R H} (hΛ : Λ ∈ (RingHom.ker (counitAlgHom R (CartierDual R H))).annihilator)
    {T : CartierDual K (K ⊗[R] H)}
    (hT : T ∈ (RingHom.ker (counitAlgHom K (CartierDual K (K ⊗[R] H)))).annihilator) (m : M) :
    Λ 1 • dualContraction ρ' T (j m) = T 1 • j (dualContraction ρ Λ m) := by sorry
