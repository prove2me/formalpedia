-- Prove2me | Theorems.hex_92.hex_5a.Thm_GlobalTheory_CompanionTheory_BZOnto_betaFun_add
-- name    : GlobalTheory.CompanionTheory.BZOnto.betaFun_add
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:18:45.827937+00:00
-- url     : https://prove2.me/theorems/925a23d0-e406-5f90-ad18-189942bc6044
-- title:
--   BZOnto: beta Fun add
-- statement:
--   The BZOnto construction uses the beta Fun add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicBetaSurjective.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MirabolicBetaSurjective.lean#L17-L20

import Mathlib
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_d5.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicBetaCompactInduction
import Definitions.hex_76.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRowM
import Definitions.hex_e1.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactSubgroupSmallAnnihilator
import Definitions.hex_79.hex_7f.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CompactSetFiniteCosetRepresentatives
import Definitions.hex_8e.hex_f6.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicBetaSurjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.BZMir.Fun GlobalTheory.CompanionTheory.BZBeta
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZOnto
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZOnto.betaFun_add (ψ : AddChar k Circle) {n : ℕ} {V : Type} [AddCommGroup V] [Module ℂ V]
    (τ : Representation ℂ (Mir k (n + 1)) V) (x y : V) (g : Mir k (n + 1)) :
    betaFun ψ τ (x + y) g = betaFun ψ τ x g + betaFun ψ τ y g := by sorry
