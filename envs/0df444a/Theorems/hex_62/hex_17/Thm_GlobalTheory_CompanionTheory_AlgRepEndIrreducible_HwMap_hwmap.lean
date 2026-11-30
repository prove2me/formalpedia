-- Prove2me | Theorems.hex_62.hex_17.Thm_GlobalTheory_CompanionTheory_AlgRepEndIrreducible_HwMap_hwmap
-- name    : GlobalTheory.CompanionTheory.AlgRepEndIrreducible.HwMap.hwmap
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T17:55:57.002869+00:00
-- url     : https://prove2.me/theorems/62170165-efa9-5056-9ce5-861e6eb5e2ad
-- title:
--   Hw Map: hwmap
-- statement:
--   The Hw Map construction uses the hwmap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/JetProofs/GraphExtend.lean#L65-L116
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/JetProofs/GraphExtend.lean#L65-L116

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

theorem GlobalTheory.CompanionTheory.AlgRepEndIrreducible.HwMap.hwmap : ∀ (n : ℕ) (ε : Fin n → Bool) (V V' : Type) [NormedAddCommGroup V] [InnerProductSpace ℂ V] [FiniteDimensional ℂ V] [NormedAddCommGroup V'] [InnerProductSpace ℂ V'] (D : Fin n → Fin n → Module.End ℂ V) (D' : Fin n → Fin n → Module.End ℂ V') (μ : Fin n → ℝ) (v : V) (v' : V'), KRel ε D → KRel ε D' → KAdj ε D → KAdj ε D' → Formalism.REAL.KHighest ε D μ v → Formalism.REAL.KHighest ε D' μ v' → v ≠ 0 → ∃ T : V →ₗ[ℂ] V', T v = v' ∧ KMap ε D D' T := by sorry
