-- Prove2me | Theorems.hex_aa.hex_53.Thm_GlobalTheory_CompanionTheory_NormPoly_polEq
-- name    : GlobalTheory.CompanionTheory.NormPoly.polEq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:38:28.421646+00:00
-- url     : https://prove2.me/theorems/aa53e7a4-fe31-55b4-9547-92acebe569b1
-- title:
--   Norm Poly: pol Eq
-- statement:
--   The Norm Poly construction uses the pol Eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsRegEllIffMemEll.lean#L50-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/IsRegEllIffMemEll.lean#L50-L56

import Mathlib
import Definitions.hex_93.hex_87.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_ThetaNormCommutation_LocalComparisonSplitting_GlobalCharacterOfInputs
import Definitions.hex_b3.hex_0b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_IsRegEllIffMemEll
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host
open GlobalTheory.BCT PositivityTheory.Rg.BcB PositivityTheory.Rg.BcB.G8
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.NormPoly
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ}

theorem GlobalTheory.CompanionTheory.NormPoly.polEq : PolEq := by sorry
