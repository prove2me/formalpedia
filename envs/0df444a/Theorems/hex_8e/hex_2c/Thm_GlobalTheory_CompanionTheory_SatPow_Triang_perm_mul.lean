-- Prove2me | Theorems.hex_8e.hex_2c.Thm_GlobalTheory_CompanionTheory_SatPow_Triang_perm_mul
-- name    : GlobalTheory.CompanionTheory.SatPow.Triang.perm_mul
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:18:07.292036+00:00
-- url     : https://prove2.me/theorems/8e2ce1fc-44aa-5a32-9c1b-b687811ae697
-- title:
--   Triang: perm mul
-- statement:
--   The Triang construction uses the perm mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BruhatWeightDecreases.lean#L353-L356
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BruhatWeightDecreases.lean#L353-L356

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

theorem GlobalTheory.CompanionTheory.SatPow.Triang.perm_mul {L : Type} [Field L] {n : ℕ} {W : Matrix (Fin n) (Fin n) L} {π : Equiv.Perm (Fin n)}
    (hW : ∀ a c, W a c = if c = π a then 1 else 0) (M : Matrix (Fin n) (Fin n) L) (a c : Fin n) :
    (W * M) a c = M (π a) c := by sorry
