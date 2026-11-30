-- Prove2me | Theorems.hex_b5.hex_d9.Thm_GlobalTheory_CompanionTheory_IwaDbl_mem_KFin_of_frame_integral
-- name    : GlobalTheory.CompanionTheory.IwaDbl.mem_KFin_of_frame_integral
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T19:17:42.210164+00:00
-- url     : https://prove2.me/theorems/b5d9b7d9-ad07-5666-879a-343658b4be61
-- title:
--   Iwa Dbl: mem KFin of frame integral
-- statement:
--   The Iwa Dbl construction uses the mem KFin of frame integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/MemKFinOfFrameIntegral.lean#L13-L57
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AdelicProofs/MemKFinOfFrameIntegral.lean#L13-L57

import Definitions.hex_9e.hex_32.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_LocGram
import Definitions.hex_18.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsDualFamilyOfIsLattice
import Definitions.hex_50.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsUniqueIsConjAt
import Definitions.hex_07.hex_a1.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_CharacterAugmentationSubspaceQuotientActionTop
import Definitions.hex_d5.hex_43.Def_Development_AutomorphicSpectrum_Proofs_MembershipProofs_ExistsBasisCols
import Definitions.hex_d7.hex_f3.Def_Development_AutomorphicSpectrum_Proofs_AdelicProofs_MemKFinOfFrameIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.CompanionTheory.IwaDbl
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.IwaDbl

theorem GlobalTheory.CompanionTheory.IwaDbl.mem_KFin_of_frame_integral {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
    (σ : E →ₐ[F] E) {Q : Matrix (Fin (n + n)) (Fin (n + n)) E} {L : Submodule (𝓞 E) (Fin n → E)}
    {v : HeightOneSpectrum (𝓞 F)} (b : GL (Fin n) (Fv F v ⊗[F] E))
    (hb : ∀ y : Fin n → Fv F v ⊗[F] E, (∀ i, y i ∈ intLoc F E v) ↔ b.1 *ᵥ y ∈ latLoc F L v) (k : GLoc σ Q v)
    (h1 : ∀ i j, ((blkGL finSumFinEquiv (b, b))⁻¹ * matHom _ σ Q k * blkGL finSumFinEquiv (b, b)).1 i j ∈ intLoc F E v)
    (h2 : ∀ i j, ((blkGL finSumFinEquiv (b, b))⁻¹ * (matHom _ σ Q k)⁻¹ * blkGL finSumFinEquiv (b, b)).1 i j ∈ intLoc F E v) :
    k ∈ KFin σ Q L v := by sorry
