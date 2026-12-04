-- Prove2me | Theorems.hex_6e.hex_33.Thm_GlobalTheory_CompanionTheory_OrbitCount_finsum_comp_eq
-- name    : GlobalTheory.CompanionTheory.OrbitCount.finsum_comp_eq
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T18:57:05.499599+00:00
-- url     : https://prove2.me/theorems/6e33252b-fd08-5370-a248-81392970c89d
-- title:
--   Orbit Count: finsum comp eq
-- statement:
--   The Orbit Count construction uses the finsum comp eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDiagonalDoubleCosets.lean#L8-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteDiagonalDoubleCosets.lean#L8-L33

import Mathlib
import Definitions.hex_c7.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_EulerFactorLevels_EulerFinOf
import Definitions.hex_f7.hex_b8.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteDiagonalDoubleCosets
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

theorem GlobalTheory.CompanionTheory.OrbitCount.finsum_comp_eq {P D : Type} (g : P → D) (f : D → ℂ) (S : Finset D)
    (hS : ∀ Q, f Q ≠ 0 → Q ∈ S) (hfin : ∀ Q ∈ S, (g ⁻¹' {Q}).Finite) :
    ∑ᶠ p, f (g p) = ∑ Q ∈ S, (Nat.card (g ⁻¹' {Q}) : ℂ) * f Q := by sorry
