-- Prove2me | Theorems.hex_73.hex_41.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_DetMod_mem_of_smul_le
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.DetMod.mem_of_smul_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-27T09:31:28.069638+00:00
-- url     : https://prove2.me/theorems/73419c85-a7c8-42d4-977e-041c44adb595
-- title:
--   Det Mod: mem of smul le
-- statement:
--   The Det Mod construction uses the mem of smul le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MultilinearSubMem.lean#L48-L74
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/MultilinearSubMem.lean#L48-L74

import Mathlib
import Definitions.hex_87.hex_76.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_MultilinearSubMem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory NumberField Matrix Filter Topology
open scoped Pointwise ENNReal
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp GlobalTheory.CompanionTheory.Ar.Cmp.DetMod

theorem GlobalTheory.CompanionTheory.Ar.Cmp.DetMod.mem_of_smul_le {O K : Type*} [CommRing O] [IsDedekindDomain O] [Field K] [Algebra O K]
    [IsFractionRing O K] (I : Submodule O K) (hI : IsFractional (nonZeroDivisors O) I)
    (hI0 : I ≠ ⊥) (𝔞 : Ideal O) (δ : K) (h : ∀ t ∈ I, δ * t ∈ 𝔞 • I) :
    ∃ a ∈ 𝔞, δ = algebraMap O K a := by sorry
