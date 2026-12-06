-- Prove2me | Theorems.hex_b8.hex_81.Thm_GlobalTheory_CompanionTheory_ConcCount_exists_inf_bound
-- name    : GlobalTheory.CompanionTheory.ConcCount.exists_inf_bound
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-05T20:15:22.096914+00:00
-- url     : https://prove2.me/theorems/b881a3d3-1b21-545a-b013-ab1a2dd9677d
-- title:
--   Conc Count: exists inf bound
-- statement:
--   The Conc Count construction uses the exists inf bound property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteLatticePointsSiegel.lean#L79-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteLatticePointsSiegel.lean#L79-L98

import Definitions.hex_27.hex_74.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_InfinitesimalCharacterLimits_AllLeaves
import Definitions.hex_d5.hex_8d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UfamConst
import Definitions.hex_9f.hex_58.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_UnipotentVanishing_InfAtUnipInvEqZero
import Definitions.hex_4c.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_ResidualSpectrum_ExponentialNegativity_NormalisedExistence_ExistsNormed
import Definitions.hex_1f.hex_a4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteLatticePointsSiegel
import Theorems.hex_b3.hex_1b.Thm_PositivityTheory_Rg_Rs_count_exists_inf_bound

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped ENNReal
open NumberField IsDedekindDomain Matrix MeasureTheory Filter Topology Polynomial
open GlobalTheory.CuspRep GlobalTheory.UnitaryBC PositivityTheory.Rg.Rs GlobalTheory.CompanionTheory.Conc
open GroundTheory.Automorphic GroundTheory.Automorphic.Reduction GroundTheory.Automorphic.AutomorphicForm
open GroundTheory.Global GroundTheory.Automorphic.CuspidalSpectrum
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.ConcCount
variable {K : Type} [Field K] [NumberField K] {n : ℕ}

theorem GlobalTheory.CompanionTheory.ConcCount.exists_inf_bound {W Q : Set (AdelicGLn.AdelicGL K n)} (hW : IsCompact W) (hQ : IsCompact Q) :
    ∃ β : ℝ, 0 ≤ β ∧ ∀ (x : Fin n → ℝ) (L : ℝ), 0 ≤ L → (∀ l m, Real.exp (x l) / Real.exp (x m) ≤ L) →
      ∀ b ∈ W, ∀ c ∈ Q, ∀ γ : GL (Fin n) K,
      AdelicGLn.diagonal K n γ = b * An.tor K x * c * (An.tor K x)⁻¹ * b⁻¹ →
      ∀ i j, ∀ w : InfinitePlace K, w ((γ : Matrix (Fin n) (Fin n) K) i j) ≤ β * L := by sorry
