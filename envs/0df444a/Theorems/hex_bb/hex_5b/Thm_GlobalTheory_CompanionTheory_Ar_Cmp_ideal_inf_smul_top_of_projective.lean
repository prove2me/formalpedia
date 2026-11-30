-- Prove2me | Theorems.hex_bb.hex_5b.Thm_GlobalTheory_CompanionTheory_Ar_Cmp_ideal_inf_smul_top_of_projective
-- name    : GlobalTheory.CompanionTheory.Ar.Cmp.ideal_inf_smul_top_of_projective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T00:40:45.126147+00:00
-- url     : https://prove2.me/theorems/bb5b93e1-6e5e-444f-8261-c03712b438ea
-- title:
--   Cmp: ideal inf smul top of projective
-- statement:
--   The Cmp construction uses the ideal inf smul top of projective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/IdealInfSmulTopOfProjective.lean#L26-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/AlgebraProofs/IdealInfSmulTopOfProjective.lean#L26-L33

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

theorem GlobalTheory.CompanionTheory.Ar.Cmp.ideal_inf_smul_top_of_projective : ∀ (O : Type) [CommRing O] (L : Type) [AddCommGroup L] [Module O L] [Module.Projective O L] (𝔞 𝔟 : Ideal O), (𝔞 ⊓ 𝔟) • (⊤ : Submodule O L) = 𝔞 • (⊤ : Submodule O L) ⊓ 𝔟 • (⊤ : Submodule O L) := by sorry
