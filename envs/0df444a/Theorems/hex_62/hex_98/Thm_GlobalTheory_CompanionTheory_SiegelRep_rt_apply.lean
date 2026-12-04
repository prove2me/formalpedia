-- Prove2me | Theorems.hex_62.hex_98.Thm_GlobalTheory_CompanionTheory_SiegelRep_rt_apply
-- name    : GlobalTheory.CompanionTheory.SiegelRep.rt_apply
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T20:27:52.206451+00:00
-- url     : https://prove2.me/theorems/629813c4-0b93-58bb-8587-9715d5e506d0
-- title:
--   Siegel Rep: rt apply
-- statement:
--   The Siegel Rep construction uses the rt apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteKTypeDecomposition.lean#L34-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteKTypeDecomposition.lean#L34-L35

import Mathlib
import Definitions.hex_b0.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousFrameEquivSymm
import Definitions.hex_b7.hex_21.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteKTypeDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.SiegelRep
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl PositivityTheory.RgEis GlobalTheory.CompanionTheory.SiegelFrame
variable {G : Type} [Group G] {K : Subgroup G} {V : Submodule ℂ (G → ℂ)}

theorem GlobalTheory.CompanionTheory.SiegelRep.rt_apply (hV : ∀ v ∈ V, ∀ k : K, (fun x => v (x * (k : G))) ∈ V) (k : K) (v : V) (x : G) :
    (rt hV k v).1 x = v.1 (x * (k : G)) := by sorry
