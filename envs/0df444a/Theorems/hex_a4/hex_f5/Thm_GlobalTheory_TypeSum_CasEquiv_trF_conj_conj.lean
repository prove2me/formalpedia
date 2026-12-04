-- Prove2me | Theorems.hex_a4.hex_f5.Thm_GlobalTheory_TypeSum_CasEquiv_trF_conj_conj
-- name    : GlobalTheory.TypeSum.CasEquiv.trF_conj_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T11:53:48.082393+00:00
-- url     : https://prove2.me/theorems/a4f50132-352b-5291-9fed-a4907bbf0bc9
-- title:
--   Cas Equiv: tr F conj conj
-- statement:
--   The Cas Equiv construction uses the tr F conj conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CasimirDifferenceOperatorEquivariant.lean#L70-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/HeightProofs/CasimirDifferenceOperatorEquivariant.lean#L70-L77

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

theorem GlobalTheory.TypeSum.CasEquiv.trF_conj_conj {g : Mx n} (hg : g ∈ UJset ε) (U V : Mx n) :
    trF (g * U * g⁻¹) (g * V * g⁻¹) = trF U V := by sorry
