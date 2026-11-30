-- Prove2me | Theorems.hex_aa.hex_b2.Thm_GlobalTheory_OddRank_const
-- name    : GlobalTheory.OddRank.const
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T04:38:40.690214+00:00
-- url     : https://prove2.me/theorems/aab2893e-49b7-5999-9db7-2c30aba0adb1
-- title:
--   Odd Rank: const
-- statement:
--   The Odd Rank construction uses the const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InertPrimeOrderParitySignRadicalIntegralForm.lean#L263-L285
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/InertPrimeOrderParitySignRadicalIntegralForm.lean#L263-L285

import Mathlib
import Definitions.hex_bc.hex_e7.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NormSumPairRankZeroOfCurveCoordNorm
import Definitions.hex_f2.hex_b3.Def_Formalism_PairingDivisors_StatementH
import Definitions.hex_ac.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_IdxEqRelIndex
import Definitions.hex_9f.hex_df.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsSplitPart
import Definitions.hex_ad.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaPullbackFirstGroupRationalPointEqSmul
import Definitions.hex_2f.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsNormOneScalarAvoidingMatrixEigenvalues
import Definitions.hex_c6.hex_14.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaSpanRationalTranslatesVacuum
import Definitions.hex_cf.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_OmEqPullOfVacuum
import Definitions.hex_09.hex_6e.Def_Formalism_SharpRestriction_Divisibility_BoundaryLocalData
import Definitions.hex_7c.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FrameEmbeddingUniqueFixed
import Definitions.hex_f7.hex_75.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ConstOfEquivariant
import Definitions.hex_78.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RelIndexImageOneSubComplexLinearEquiv
import Definitions.hex_67.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CharacterAtInertComponent
import Definitions.hex_42.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RelIndexNeZeroOfMoves
import Definitions.hex_dc.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ThetaLatticeIndex
import Definitions.hex_c9.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ProdSqNormEmbT
import Definitions.hex_2f.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_WeilRepresentationVacuumSignInertPlaces
import Definitions.hex_04.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_DetRationalMatrixTwoSidedMulEqProdEmbeddings
import Definitions.hex_c0.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RationalMatrixMulThetaLattices
import Definitions.hex_db.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_InertPrimeOrderParitySignRadicalIntegralForm
import Theorems.hex_f8.hex_ab.Thm_GlobalTheory_HasQExpansion_const
import Theorems.hex_a2.hex_23.Thm_GlobalTheory_RatRow_adj_adj
import Theorems.hex_c6.hex_7e.Thm_GlobalTheory_RatRow_adj_one_sub
import Theorems.hex_ff.hex_a5.Thm_GlobalTheory_RatRow_det_adj
import Theorems.hex_8f.hex_28.Thm_GlobalTheory_RatRow_hf_unitary
import Theorems.hex_63.hex_8c.Thm_GlobalTheory_RatRow_isRat_one
import Theorems.hex_be.hex_eb.Thm_GlobalTheory_RatRow_klat
import Theorems.hex_ab.hex_bf.Thm_GlobalTheory_WeilInter_klat

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Classical Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.TaylorLogMetric Formalism.MainNotions.StandardLatticesGL3 GlobalTheory.NormSum GlobalTheory.RatEqui GlobalTheory.InertParity
open scoped BigOperators Pointwise
noncomputable section
open GlobalTheory GlobalTheory.OddRank
open GlobalTheory.VacuumScalar GlobalTheory.NormSum.VacMove
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ} {N N' : ℕ}
open GlobalTheory.RatRow (adj_adj klat isRat_one hf_unitary det_adj adj_one_sub)

theorem GlobalTheory.OddRank.const (hc : Crv D cc δ) {A₁ : AddSubgroup (VC D N N')} (k1 : KLat D (tor0 D cc δ) A₁)
    (u : VC D N N' ≃ₗ[ℂ] VC D N N') (hu : ∀ z w, Hf D (tor0 D cc δ) (u z) (u w) = Hf D (tor0 D cc δ) z w)
    (hA : ∀ x, x ∈ La0 D (tor0 D cc δ) N N' ↔ u x ∈ A₁) {w : D.host.E} (hw : w ≠ 0) {k i : ℕ}
    (hd : LinearMap.det (LinearMap.id - (u.symm : VC D N N' →ₗ[ℂ] VC D N N')) = ∏ τ, embT D τ w ^ k)
    (hm : ∃ m : ℕ, 0 < m ∧ ∀ x ∈ La0 D (tor0 D cc δ) N N', ∃ y ∈ La0 D (tor0 D cc δ) N N',
      u.symm y ∈ La0 D (tor0 D cc δ) N N' ∧ m • x = y - u.symm y)
    (hs : ∀ (b : D.host.E) x, u (scal D N N' b x) = scal D N N' b (u x))
    (hi : A₁.relIndex (La0 D (tor0 D cc δ) N N') = i ^ k) (hi0 : i ≠ 0) (hiv : Ev D i)
    {y : D.host.E} {y₁ c : 𝓞 D.host.E} (a1 : y₁ ≠ 0) (a2 : c ≠ 0) (h : y * c = y₁)
    (hk : Even k ∨ ∀ τ, ‖embT D τ y‖ = ‖embT D τ w‖) {th : VC D N N' → ℂ}
    (hth : th ∈ Th D (tor0 D cc δ) (stdL D N) (stdL D N')) :
    (fun z => th (u.symm z)) = (sgn D i ^ k * ((sN y₁ * sN c) ^ k * ∏ τ, ((‖embT D τ w‖ : ℂ) / embT D τ w) ^ k)) •
      Iop D (tor0 D cc δ) (La0 D (tor0 D cc δ) N N') A₁ th := by sorry
