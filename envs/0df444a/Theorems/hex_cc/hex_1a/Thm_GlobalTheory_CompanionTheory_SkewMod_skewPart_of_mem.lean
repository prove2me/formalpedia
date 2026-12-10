-- Prove2me | Theorems.hex_cc.hex_1a.Thm_GlobalTheory_CompanionTheory_SkewMod_skewPart_of_mem
-- name    : GlobalTheory.CompanionTheory.SkewMod.skewPart_of_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T10:50:36.862548+00:00
-- url     : https://prove2.me/theorems/cc1ab747-be93-509e-91ef-e09ed1de433d
-- title:
--   Skew Mod: skew Part of mem
-- statement:
--   The Skew Mod construction uses the skew Part of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HaarSkewMatricesConjScaling.lean#L31-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/HaarSkewMatricesConjScaling.lean#L31-L33

import Mathlib
import Definitions.hex_cf.hex_a4.Def_Development_WeilBound_RepresentationTheoryGL_RegularisedSiegelWeil_SingularNullSets_WeakApproximationFinitePlace
import Definitions.hex_76.hex_6d.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsRadNMulLevM
import Definitions.hex_8b.hex_80.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianMeasureConjugation
import Definitions.hex_7a.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HaarSkewMatricesConjScaling
import Theorems.hex_b8.hex_50.Thm_GlobalTheory_SkewVol_skewPart_of_mem

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Matrix NNReal ENNReal TensorProduct
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.L2.Theta Formalism.L2.Pj Formalism.IndefR.Datum MeasureTheory Filter
open GlobalTheory.AutomorphicL2Unitary GlobalTheory.AdelicU GlobalTheory.Doubling GlobalTheory.Cont GlobalTheory.MixModel
open GlobalTheory.CompanionTheory.QKAvg
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SkewMod
open GlobalTheory.CompanionTheory.IwaAd GlobalTheory.CompanionTheory.CgMod
variable {D : D7} {n : ℕ}

theorem GlobalTheory.CompanionTheory.SkewMod.skewPart_of_mem {s : Mx D n n} (hs : s ∈ skewA D n) : skewPart D n s = s := by sorry
