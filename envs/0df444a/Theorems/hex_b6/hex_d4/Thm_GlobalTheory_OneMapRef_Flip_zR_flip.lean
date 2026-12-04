-- Prove2me | Theorems.hex_b6.hex_d4.Thm_GlobalTheory_OneMapRef_Flip_zR_flip
-- name    : GlobalTheory.OneMapRef.Flip.zR_flip
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:47:09.479705+00:00
-- url     : https://prove2.me/theorems/b6d4c31a-0daf-5372-9ccd-d29844a84aa4
-- title:
--   Flip: z R flip
-- statement:
--   The Flip construction uses the z R flip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsConjugateModelSameThetaFunctions.lean#L118-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsConjugateModelSameThetaFunctions.lean#L118-L144

import Mathlib
import Definitions.hex_f1.hex_3d.Def_Formalism_LocalToGlobal_IndefiniteReal_FWTie
import Definitions.hex_41.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FibExtMarked
import Definitions.hex_f5.hex_70.Def_Development_AbelianVarietyTheory_Proofs_SiegelThetaTransformation_ThetaKernelOrthonormalFrameInDomainPeriodLinear
import Definitions.hex_b6.hex_49.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_SmulMemOfIsIntegral
import Definitions.hex_29.hex_40.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsInvariantNatLengthLattice
import Definitions.hex_dd.hex_40.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolyDerivRenameOfConvex
import Definitions.hex_37.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ConvexAndDifferentiableOnTsumCexp
import Definitions.hex_b7.hex_06.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsConjugateModelSameThetaFunctions
import Theorems.hex_13.hex_3a.Thm_Formalism_FrobeniusOrbits_Final_conj
import Theorems.hex_dc.hex_92.Thm_Formalism_L2_DIV_IsAbsIrrChar_conj
import Theorems.hex_c9.hex_9d.Thm_Formalism_L2_Host_Frame_conj

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.OneMapRef GlobalTheory.OneMapRef.Flip
open NumberField Matrix Complex ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.FD GlobalTheory.ThFr
open GlobalTheory.SW hiding Level
open ReciprocityTheory.ChartRestriction.G.I2 (polyDeriv)
open scoped ComplexConjugate Classical
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r g n : ℕ}
variable {X X' : Data E r} {bas : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X.Λ} {bas' : (Fin g ⊕ Fin g → ℤ) ≃ₗ[ℤ] X'.Λ}
  {idx : Fin g ≃ X.Ψ × Fin r} {idx' : Fin g ≃ X'.Ψ × Fin r} {x : Frame X.Ψ r} {x' : Frame X'.Ψ r}

theorem GlobalTheory.OneMapRef.Flip.zR_flip (e : X.Ψ → X'.Ψ) (he : ∀ τ, (e τ).1 = ComplexEmbedding.conjugate τ.1) (hG : X'.Gm = -X.Gm)
    (hp : X'.p0 + X.p0 = r) (hi : ∀ j, idx' j = (e (idx j).1, (idx j).2.rev)) (hx : Ker.IsONFr X x)
    (hx' : ∀ τ a b, x' (e τ) a b = conj (x τ a b.rev)) {v : Ker.WR X n} {v' : Ker.WR X' n}
    (hv : ∀ τ k a, v' (e τ) k a = conj (v τ k a)) : Ker.zR X' idx' x' v' = Ker.zR X idx x v := by sorry
