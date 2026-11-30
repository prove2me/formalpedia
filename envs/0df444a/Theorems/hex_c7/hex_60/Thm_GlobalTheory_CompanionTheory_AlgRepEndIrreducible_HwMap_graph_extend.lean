-- Prove2me | Theorems.hex_c7.hex_60.Thm_GlobalTheory_CompanionTheory_AlgRepEndIrreducible_HwMap_graph_extend
-- name    : GlobalTheory.CompanionTheory.AlgRepEndIrreducible.HwMap.graph_extend
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T17:55:49.013668+00:00
-- url     : https://prove2.me/theorems/c760b50c-a6d9-5934-9e32-bacb06fb3581
-- title:
--   Hw Map: graph extend
-- statement:
--   The Hw Map construction uses the graph extend property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/JetProofs/GraphExtend.lean#L27-L63
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/JetProofs/GraphExtend.lean#L27-L63

import Mathlib
import Definitions.hex_4f.hex_62.Def_Development_AutomorphicSpectrum_Definitions_JetCones_SymCapRev
import Definitions.hex_03.hex_15.Def_Formalism_RealPlaceAnalysis_ThirdArithmeticHolds
import Definitions.hex_5b.hex_a9.Def_Formalism_RealPlaceAnalysis_FinalF
import Definitions.hex_a0.hex_45.Def_Development_AutomorphicSpectrum_Proofs_JetProofs_EvFirst
import Definitions.hex_51.hex_d7.Def_Development_AutomorphicSpectrum_Proofs_JetProofs_GraphExtend
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.CompanionTheory.AlgRepEndIrreducible PI.UpqRep Matrix
open scoped InnerProductSpace
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.AlgRepEndIrreducible GlobalTheory.CompanionTheory.AlgRepEndIrreducible.HwMap

theorem GlobalTheory.CompanionTheory.AlgRepEndIrreducible.HwMap.graph_extend {n : ℕ} {ε : Fin n → Bool} {V V' : Type} [NormedAddCommGroup V]
    [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [AddCommGroup V'] [Module ℂ V']
    {D : Fin n → Fin n → Module.End ℂ V} {D' : Fin n → Fin n → Module.End ℂ V'} (h : KAdj ε D)
    (G : Submodule ℂ (V × V')) (hG : ∀ g ∈ G, g.1 = 0 → g.2 = 0)
    (hst : ∀ a b, ε a = ε b → ∀ g ∈ G, (D a b g.1, D' a b g.2) ∈ G) :
    ∃ T : V →ₗ[ℂ] V', (∀ g ∈ G, T g.1 = g.2) ∧ KMap ε D D' T := by sorry
