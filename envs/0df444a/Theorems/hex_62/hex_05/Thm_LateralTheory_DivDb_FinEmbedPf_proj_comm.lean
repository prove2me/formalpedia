-- Prove2me | Theorems.hex_62.hex_05.Thm_LateralTheory_DivDb_FinEmbedPf_proj_comm
-- name    : LateralTheory.DivDb.FinEmbedPf.proj_comm
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T18:50:05.423225+00:00
-- url     : https://prove2.me/theorems/6205e817-a70e-5bc2-b1aa-f054198f6f2a
-- title:
--   Fin Embed Pf: proj comm
-- statement:
--   The Fin Embed Pf construction uses the proj comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FinEmbedPf.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/DivisorCycles/FinEmbedPf.lean#L17-L23

import Definitions.hex_42.hex_24.Def_Development_EtaleCohomology_DivisorCycles_CycleCount
import Definitions.hex_96.hex_b5.Def_Development_EtaleCohomology_DivisorCycles_FinEmbedPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix PositivityTheory.AutomorphicGaloisHodgeTate.Div
open LateralTheory LateralTheory.DivDb LateralTheory.DivDb.FinEmbedPf
variable {K V U ι : Type} [Field K] [AddCommGroup V] [Module K V] [FiniteDimensional K V]
  [AddCommGroup U] [Module K U]

theorem LateralTheory.DivDb.FinEmbedPf.proj_comm {E : Type} [AddCommGroup E] [Module K E] (p q : Submodule K E) (h : IsCompl p q)
    (φ : E →ₗ[K] E) (hp : ∀ v ∈ p, φ v ∈ p) (hq : ∀ v ∈ q, φ v ∈ q) (x : E) :
    p.projection q h (φ x) = φ (p.projection q h x) := by sorry
