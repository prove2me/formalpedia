-- Prove2me | Theorems.hex_db.hex_50.Thm_GlobalTheory_CompanionTheory_SwapRoot_weyl_sub_one_entries_integral
-- name    : GlobalTheory.CompanionTheory.SwapRoot.weyl_sub_one_entries_integral
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:25:03.029135+00:00
-- url     : https://prove2.me/theorems/db50e636-285d-58c7-a261-eb19ba597c0a
-- title:
--   Swap Root: weyl sub one entries integral
-- statement:
--   The Swap Root construction uses the weyl sub one entries integral property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SimpleReflectionMemMaximalCompact.lean#L39-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/SimpleReflectionMemMaximalCompact.lean#L39-L41

import Mathlib
import Definitions.hex_6f.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_IwahoriFactorisation_StrictDominance_UnitaryExtremality_SatPowNonvan
import Definitions.hex_03.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConjTransposeAntidiagFixed
import Definitions.hex_b5.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SimpleReflectionMemMaximalCompact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory.PRep Formalism.UG GlobalTheory.LFun PositivityTheory.SphericalProduct GlobalTheory.CompanionTheory.SwapRoot Matrix
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SwapRoot
variable {L : Type} [Field L]
variable [Valued L (WithZero (Multiplicative ℤ))]

theorem GlobalTheory.CompanionTheory.SwapRoot.weyl_sub_one_entries_integral (p r : Fin 2) : Valued.v ((w2 L - 1) p r) ≤ 1 := by sorry
