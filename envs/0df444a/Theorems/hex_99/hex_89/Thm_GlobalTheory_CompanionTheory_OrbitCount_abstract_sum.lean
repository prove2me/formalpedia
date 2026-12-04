-- Prove2me | Theorems.hex_99.hex_89.Thm_GlobalTheory_CompanionTheory_OrbitCount_abstract_sum
-- name    : GlobalTheory.CompanionTheory.OrbitCount.abstract_sum
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T18:54:27.466031+00:00
-- url     : https://prove2.me/theorems/9989fbe6-44e3-52d7-b042-e01a267fb7ae
-- title:
--   Orbit Count: abstract sum
-- statement:
--   The Orbit Count construction uses the abstract sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDiagonalDoubleCosets.lean#L35-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDiagonalDoubleCosets.lean#L35-L84

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_f7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiagonalDoubleCosets
import Theorems.hex_b6.hex_0d.Thm_Formalism_MainNotions_Lnk_Mod_hf
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.BCT PositivityTheory.Rg.BcB.G8.Fin
open scoped Classical
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.OrbitCount

theorem GlobalTheory.CompanionTheory.OrbitCount.abstract_sum {D D₁ P : Type} (π : D → D₁) (Ψ : D₁ → P → D)
    (hπ : ∀ q p, π (Ψ q p) = q) (f : D → ℂ) (hf : (Function.support f).Finite) (c : D₁ → ℂ)
    (hfib : ∀ Q, f Q ≠ 0 → (Ψ (π Q) ⁻¹' {Q}).Finite) :
    ∑ᶠ Q, (c (π Q) * (Nat.card (Ψ (π Q) ⁻¹' {Q}) : ℂ)) * f Q =
      ∑ᶠ q, c q * ∑ᶠ p, f (Ψ q p) := by sorry
