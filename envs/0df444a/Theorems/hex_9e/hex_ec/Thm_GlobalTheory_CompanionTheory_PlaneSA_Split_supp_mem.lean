-- Prove2me | Theorems.hex_9e.hex_ec.Thm_GlobalTheory_CompanionTheory_PlaneSA_Split_supp_mem
-- name    : GlobalTheory.CompanionTheory.PlaneSA.Split.supp_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T22:08:32.82824+00:00
-- url     : https://prove2.me/theorems/9eec0b07-b907-58f0-acbc-b6c5e57ca1e7
-- title:
--   Split: supp mem
-- statement:
--   The Split construction uses the supp mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionIsotropicSplitAllPlaces.lean#L342-L373
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/QuaternionIsotropicSplitAllPlaces.lean#L342-L373

import Mathlib
import Definitions.hex_30.hex_fe.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_PlaneSupports_PlaneSupp
import Definitions.hex_4d.hex_d6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HermitianPlaneStrongApprox
import Definitions.hex_e2.hex_4a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_WeakApproximationIntegral
import Definitions.hex_09.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_StrongApproxClosureMul
import Definitions.hex_77.hex_bf.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SupportProductOverPlaces
import Definitions.hex_6e.hex_d1.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_AdelicQuaternionNeighbourhood
import Definitions.hex_e5.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_QuaternionIsotropicSplitAllPlaces
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes IsDedekindDomain NumberField GlobalTheory.Published GlobalTheory.CompanionTheory.PlaneSA Topology
open scoped TensorProduct Quaternion
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.PlaneSA GlobalTheory.CompanionTheory.PlaneSA.Split
variable {F : Type} [Field F] [NumberField F] {d β : F}

theorem GlobalTheory.CompanionTheory.PlaneSA.Split.supp_mem {a b : F} (hab : β = a ^ 2 - d * b ^ 2) (hd : d ≠ 0) (hβ : β ≠ 0) (s u : Pl F)
    {g : Q d β (AF F)} (hg : g ∈ SuppAt d β {u}) : g ∈ closure (SAQ d β s) := by sorry
