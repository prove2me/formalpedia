-- Prove2me | Theorems.hex_94.hex_e6.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_mem_ideal_smul_top_iff_coord
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.mem_ideal_smul_top_iff_coord
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T09:36:18.483813+00:00
-- url     : https://prove2.me/theorems/94e6b0d1-bdbd-411d-966d-5c1e0f0c935e
-- title:
--   Cmp: mem ideal smul top iff coord
-- statement:
--   The Cmp construction uses the mem ideal smul top iff coord property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/IdealInfSmulTopOfProjective.lean#L8-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/IdealInfSmulTopOfProjective.lean#L8-L24

import Mathlib
import Definitions.hex_87.hex_3f.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_IdealInfSmulTopOfProjective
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
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Cmp

theorem GlobalTheory.CompanionTheory.Ar.Cmp.mem_ideal_smul_top_iff_coord {O : Type} [CommRing O] {L : Type} [AddCommGroup L]
    [Module O L] (s : L →ₗ[O] (L →₀ O))
    (hs : Function.LeftInverse (Finsupp.linearCombination O (id : L → L)) s)
    (𝔠 : Ideal O) (x : L) :
    x ∈ 𝔠 • (⊤ : Submodule O L) ↔ ∀ i, s x i ∈ 𝔠 := by sorry
