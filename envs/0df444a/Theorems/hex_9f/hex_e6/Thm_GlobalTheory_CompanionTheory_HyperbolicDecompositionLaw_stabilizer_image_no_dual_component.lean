-- Prove2me | Theorems.hex_9f.hex_e6.Thm_GlobalTheory_CompanionTheory_HyperbolicDecompositionLaw_stabilizer_image_no_dual_component
-- name    : GlobalTheory.CompanionTheory.HyperbolicDecompositionLaw.stabilizer_image_no_dual_component
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T10:54:26.262598+00:00
-- url     : https://prove2.me/theorems/9fe6876e-015b-5c16-849b-147b8fbde0a2
-- title:
--   Hyperbolic Decomposition Law: stabilizer image no dual component
-- statement:
--   The Hyperbolic Decomposition Law construction uses the stabilizer image no dual component property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StabilizerImageNoDualComponent.lean#L40-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/StabilizerImageNoDualComponent.lean#L40-L49

import Mathlib
import Definitions.hex_4f.hex_7d.Def_Development_WeilBound_RepresentationTheoryGL_EisensteinSeries_SiegelEisensteinHalfPlane_SphericalSplitting_SphericalEisensteinGrowth
import Definitions.hex_a2.hex_5e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StabilizerImageNoDualComponent
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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

theorem GlobalTheory.CompanionTheory.HyperbolicDecompositionLaw.stabilizer_image_no_dual_component (d : HypDec T T₀ r) (p : stab d) : d.pY ⬝ (mt T p ⬝ d.j0) = 0 := by sorry
