-- Prove2me | Theorems.hex_60.hex_0b.Thm_GlobalTheory_CompanionTheory_BZPairDescend_pair_iterPhi
-- name    : GlobalTheory.CompanionTheory.BZPairDescend.pair_iterPhi
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T18:54:03.935286+00:00
-- url     : https://prove2.me/theorems/600b0c77-5040-5843-974e-7f0e34f912ff
-- title:
--   BZPair Descend: pair iter Phi
-- statement:
--   The BZPair Descend construction uses the pair iter Phi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairIterPhiMir.lean#L39-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/PairIterPhiMir.lean#L39-L56

import Mathlib
import Definitions.hex_be.hex_1c.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_SegmentCuspLines_CuspLinesIrr
import Definitions.hex_85.hex_ed.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_DerUnipLeUnipB
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_b9.hex_e9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsSmoothIterPhi
import Definitions.hex_97.hex_e4.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_InvariantPairingMirabolicSmooth
import Definitions.hex_85.hex_52.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_PairIterPhiMir
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZSeg GlobalTheory.BZMir Zc
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZPairDescend
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
set_option maxHeartbeats 2000000

theorem GlobalTheory.CompanionTheory.BZPairDescend.pair_iterPhi (ψ : AddChar k Circle) (hc : Continuous ψ) (h1 : ψ ≠ 1) (n j : ℕ) {V V' : Type} [AddCommGroup V]
    [Module ℂ V] [AddCommGroup V'] [Module ℂ V'] (π : Representation ℂ (GL (Fin (n + 1 + j + 1)) k) V)
    (π' : Representation ℂ (GL (Fin (n + 1 + j + 1)) k) V') (hs : IsSmooth π) (hs' : IsSmooth π')
    (B : V →ₗ[ℂ] V' →ₗ[ℂ] ℂ) (hB : ∀ g v v', B (π g v) (π' g v') = B v v') (hn : ∀ v, v ≠ 0 → ∃ v', B v v' ≠ 0) :
    ∃ B' : (iterPhi k ψ j (resM k π)).V →ₗ[ℂ] (iterPhi k ψ⁻¹ j (resM k π')).V →ₗ[ℂ] ℂ,
      (∀ (p : Mir k (n + 1)) w w', B' ((iterPhi k ψ j (resM k π)).ρ p w) ((iterPhi k ψ⁻¹ j (resM k π')).ρ p w') =
        ((detChar (Fin (n + 1 + 1)) (absPow k (j : ℂ)) (p : GL (Fin (n + 1 + 1)) k) : ℂˣ) : ℂ) * B' w w') ∧
      (∀ w, w ≠ 0 → ∃ w', B' w w' ≠ 0) := by sorry
