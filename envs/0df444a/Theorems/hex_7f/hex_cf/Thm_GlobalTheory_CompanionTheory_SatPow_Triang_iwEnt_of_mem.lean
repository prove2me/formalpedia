-- Prove2me | Theorems.hex_7f.hex_cf.Thm_GlobalTheory_CompanionTheory_SatPow_Triang_iwEnt_of_mem
-- name    : GlobalTheory.CompanionTheory.SatPow.Triang.iwEnt_of_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:18:17.12337+00:00
-- url     : https://prove2.me/theorems/7fcfcfe1-5a14-5fa3-8adf-f6ebfdd0964a
-- title:
--   Triang: iw Ent of mem
-- statement:
--   The Triang construction uses the iw Ent of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BruhatWeightDecreases.lean#L86-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/BruhatWeightDecreases.lean#L86-L107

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

theorem GlobalTheory.CompanionTheory.SatPow.Triang.iwEnt_of_mem {g : GL (Fin n) L} (hg : g ∈ IwGL L n) : IwEnt (g : Matrix (Fin n) (Fin n) L) := by sorry
