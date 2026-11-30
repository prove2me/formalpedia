-- Prove2me | Theorems.hex_a5.hex_a6.Thm_GlobalTheory_CompanionTheory_BruhatIw_exists_eich
-- name    : GlobalTheory.CompanionTheory.BruhatIw.exists_eich
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:52:37.388369+00:00
-- url     : https://prove2.me/theorems/a5a62f60-8041-535d-8d19-fc05832a38c5
-- title:
--   Bruhat Iw: exists eich
-- statement:
--   The Bruhat Iw construction uses the exists eich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryIwasawaBruhatDecomposition.lean#L108-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryIwasawaBruhatDecomposition.lean#L108-L157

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
variable {L : Type} [Field L] {σ : L →+* L} {n : ℕ}

theorem GlobalTheory.CompanionTheory.BruhatIw.exists_eich (hσ : ∀ x, σ (σ x) = x) {p : Fin n} (hp : p ≠ p.rev) {z : Fin n → L} (hz : z p = 1)
    (hiso : ∑ c, z c * σ (z c.rev) = 0) : ∃ T : GU σ n, mat T = eichM σ p z := by sorry
