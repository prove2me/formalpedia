-- Prove2me | Theorems.hex_a9.hex_f2.Thm_GlobalTheory_CompanionTheory_SatPow_Triang_minor_diag
-- name    : GlobalTheory.CompanionTheory.SatPow.Triang.minor_diag
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:18:04.557342+00:00
-- url     : https://prove2.me/theorems/a9f26351-c124-5db0-949a-cfeef665ff8e
-- title:
--   Triang: minor diag
-- statement:
--   The Triang construction uses the minor diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BruhatWeightDecreases.lean#L130-L150
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BruhatWeightDecreases.lean#L130-L150

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_c5.hex_04.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsStrictDom
import Definitions.hex_55.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsPermWOne
import Definitions.hex_42.hex_4f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemIwUIff
import Definitions.hex_9a.hex_d9.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_IwahoriEntryBound
import Definitions.hex_3c.hex_e5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_BruhatWeightDecreases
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SatPow GlobalTheory.CompanionTheory.SatPow.Triang
open scoped Pointwise
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))] {n : ℕ}
variable {ι : Type} [Fintype ι] [DecidableEq ι]

theorem GlobalTheory.CompanionTheory.SatPow.Triang.minor_diag {M : Matrix (Fin n) (Fin n) L} (hM : IwEnt M) (hd : ∀ i, Valued.v (M i i) = 1)
    {f : ι → Fin n} (hf : Function.Injective f) : Valued.v (M.submatrix f f).det = 1 := by sorry
