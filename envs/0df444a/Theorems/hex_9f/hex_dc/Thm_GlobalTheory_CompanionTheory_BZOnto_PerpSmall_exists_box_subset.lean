-- Prove2me | Theorems.hex_9f.hex_dc.Thm_GlobalTheory_CompanionTheory_BZOnto_PerpSmall_exists_box_subset
-- name    : GlobalTheory.CompanionTheory.BZOnto.PerpSmall.exists_box_subset
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:10:24.924615+00:00
-- url     : https://prove2.me/theorems/9fdcd23b-6ce0-5676-9233-583b4a1307af
-- title:
--   Perp Small: exists box subset
-- statement:
--   The Perp Small construction uses the exists box subset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCompactSubgroupSmallAnnihilator.lean#L36-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ExistsCompactSubgroupSmallAnnihilator.lean#L36-L46

import Mathlib
import Definitions.hex_ca.hex_28.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_TwistedKernels_ExPhiPlusOnto
import Definitions.hex_d5.hex_82.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicBetaCompactInduction
import Definitions.hex_76.hex_05.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ContinuousRowM
import Definitions.hex_e3.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_AddCharConductorAndHaarIntegersExist
import Definitions.hex_e1.hex_fb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ExistsCompactSubgroupSmallAnnihilator
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.BZMir GlobalTheory.BZMir.Fun GlobalTheory.CompanionTheory.BZBeta GlobalTheory.CompanionTheory.BZOnto GlobalTheory.SplitWeil ValuativeRel
open scoped Topology
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZOnto GlobalTheory.CompanionTheory.BZOnto.PerpSmall
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.CompanionTheory.BZOnto.PerpSmall.exists_box_subset {m : ℕ} {Ω : Set (Fin m → k)} (hΩ : Ω ∈ 𝓝 (0 : Fin m → k)) :
    ∃ r : kˣ, (box m r : Set (Fin m → k)) ⊆ Ω := by sorry
