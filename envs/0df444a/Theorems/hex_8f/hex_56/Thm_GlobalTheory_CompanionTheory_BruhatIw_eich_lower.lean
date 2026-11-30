-- Prove2me | Theorems.hex_8f.hex_56.Thm_GlobalTheory_CompanionTheory_BruhatIw_eich_lower
-- name    : GlobalTheory.CompanionTheory.BruhatIw.eich_lower
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T21:52:26.588911+00:00
-- url     : https://prove2.me/theorems/8f56ed42-6d67-5b8e-91c3-2284e337f375
-- title:
--   Bruhat Iw: eich lower
-- statement:
--   The Bruhat Iw construction uses the eich lower property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryIwasawaBruhatDecomposition.lean#L188-L197
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/UnitaryIwasawaBruhatDecomposition.lean#L188-L197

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

theorem GlobalTheory.CompanionTheory.BruhatIw.eich_lower (σ : L →+* L) {p : Fin n} {z : Fin n → L} (hz : ∀ c, p < c → z c = 0) {i j : Fin n} (hij : i < j) :
    eichM σ p z i j = 0 := by sorry
