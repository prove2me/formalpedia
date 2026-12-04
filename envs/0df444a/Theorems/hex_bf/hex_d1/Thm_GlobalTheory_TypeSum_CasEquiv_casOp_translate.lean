-- Prove2me | Theorems.hex_bf.hex_d1.Thm_GlobalTheory_TypeSum_CasEquiv_casOp_translate
-- name    : GlobalTheory.TypeSum.CasEquiv.casOp_translate
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T11:50:31.019784+00:00
-- url     : https://prove2.me/theorems/bfd1c239-b579-589b-8f46-4fbb55e651e8
-- title:
--   Cas Equiv: cas Op translate
-- statement:
--   The Cas Equiv construction uses the cas Op translate property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CasimirDifferenceOperatorEquivariant.lean#L130-L135
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CasimirDifferenceOperatorEquivariant.lean#L130-L135

import Mathlib
import Definitions.hex_b7.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_InnerDRepSq
import Definitions.hex_ad.hex_89.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_OrthonormalBasesMemUnitaryLieAlgebraStatement
import Definitions.hex_70.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SkewHermitianOrthonormalBasisTraceOrthonormalStatement
import Definitions.hex_98.hex_9a.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ReTraceHermitianOrthonormalBasisMulEqIteStatement
import Definitions.hex_3c.hex_01.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ReTraceSkewHermitianMulHermitianOrthonormalBasisStatement
import Definitions.hex_e7.hex_17.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_SignatureLieSetExpandOrthonormalBasesStatement
import Definitions.hex_0a.hex_a3.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CasimirDifferenceOperatorEquivariant
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Formalism.REAL Formalism.MainNotions.S Formalism.L2.Theta GlobalTheory.SmoothGlob GlobalTheory.TypeSum GlobalTheory.TypeSum.CasBasis GlobalTheory.LowTypeDetermined
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.TypeSum GlobalTheory.TypeSum.CasEquiv
variable {n : ℕ} {ε : Fin n → Bool} {H : Type} [NormedAddCommGroup H] [InnerProductSpace ℂ H]
  {σ : Mx n → (H →L[ℂ] H)}
variable [CompleteSpace H]
omit [CompleteSpace H]

theorem GlobalTheory.TypeSum.CasEquiv.casOp_translate (hσ : IsURepOn (UJset ε) σ) {d e : ℕ} {X : Fin d → Mx n} {Y : Fin e → Mx n}
    (hX : ∀ i, X i ∈ lieSet ε) (hY : ∀ b, Y b ∈ lieSet ε) {g : Mx n} (hg : g ∈ UJset ε) {v : H} (hv : Sm ε σ v) :
    casOp σ X Y (σ g v) = σ g (casOp σ (fun i => g⁻¹ * X i * g) (fun b => g⁻¹ * Y b * g) v) := by sorry
