-- Prove2me | Theorems.hex_80.hex_4e.Thm_GlobalTheory_CompanionTheory_BruhatIw_exists_pivot
-- name    : GlobalTheory.CompanionTheory.BruhatIw.exists_pivot
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T21:53:35.890126+00:00
-- url     : https://prove2.me/theorems/804e7c7c-43ee-515e-ac71-f4a38f682824
-- title:
--   Bruhat Iw: exists pivot
-- statement:
--   The Bruhat Iw construction uses the exists pivot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryIwasawaBruhatDecomposition.lean#L358-L403
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryIwasawaBruhatDecomposition.lean#L358-L403

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_55.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPermWOne
import Definitions.hex_42.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIwUIff
import Definitions.hex_8f.hex_fe.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwasawaBruhatDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SatPow
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BruhatIw
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {σ : L →+* L} {n : ℕ}

theorem GlobalTheory.CompanionTheory.BruhatIw.exists_pivot (hσv : ∀ x, Valued.v (σ x) = Valued.v x) (x : Fin n → L) (hx : ∃ c, x c ≠ 0)
    (hiso : ∑ c, x c * σ (x c.rev) = 0) :
    ∃ p, x p ≠ 0 ∧ p ≠ p.rev ∧ (∀ c, Valued.v (x c) ≤ Valued.v (x p)) ∧
      ∀ c, c < p → Valued.v (x c) < Valued.v (x p) := by sorry
