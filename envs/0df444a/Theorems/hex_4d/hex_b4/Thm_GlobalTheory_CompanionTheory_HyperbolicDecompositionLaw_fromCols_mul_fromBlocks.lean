-- Prove2me | Theorems.hex_4d.hex_b4.Thm_GlobalTheory_CompanionTheory_HyperbolicDecompositionLaw_fromCols_mul_fromBlocks
-- name    : GlobalTheory.CompanionTheory.HyperbolicDecompositionLaw.fromCols_mul_fromBlocks
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-10T10:53:47.108485+00:00
-- url     : https://prove2.me/theorems/4db4b6d8-ef2f-53a1-acc4-253b1b1c5731
-- title:
--   Hyperbolic Decomposition Law: from Cols mul from Blocks
-- statement:
--   The Hyperbolic Decomposition Law construction uses the from Cols mul from Blocks property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StabilizerImageNoDualComponent.lean#L71-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StabilizerImageNoDualComponent.lean#L71-L74

import Mathlib
import Definitions.hex_4f.hex_7d.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SphericalSplitting_SphericalEisensteinGrowth
import Definitions.hex_a2.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabilizerImageNoDualComponent
import Theorems.hex_f2.hex_10.Thm_GlobalTheory_LocalQuad_HermClass_Congr_fromBlocks
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped NNReal
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum
open GlobalTheory.Doubling GlobalTheory.MixModel GlobalTheory.RegSW PositivityTheory.RegularEisensteinLemmas
open GlobalTheory.Core.Rk.SWLaw (zeroSp)
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.HyperbolicDecompositionLaw
variable {D : D7} {T T₀ T' : HSp D} {r : ℕ}
variable {R : Type} [CommRing R] {n a b : ℕ}

theorem GlobalTheory.CompanionTheory.HyperbolicDecompositionLaw.fromCols_mul_fromBlocks (P : Matrix (Fin n) (Fin a) R) (Q : Matrix (Fin n) (Fin b) R)
    (x : Matrix (Fin a) (Fin a) R) (y : Matrix (Fin a) (Fin b) R) (z : Matrix (Fin b) (Fin b) R) :
    Matrix.fromCols P Q * Matrix.fromBlocks x y 0 z = Matrix.fromCols (P * x) (P * y + Q * z) := by sorry
