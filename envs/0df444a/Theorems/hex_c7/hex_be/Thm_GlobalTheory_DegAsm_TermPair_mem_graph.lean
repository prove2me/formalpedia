-- Prove2me | Theorems.hex_c7.hex_be.Thm_GlobalTheory_DegAsm_TermPair_mem_graph
-- name    : GlobalTheory.DegAsm.TermPair.mem_graph
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:45:35.255564+00:00
-- url     : https://prove2.me/theorems/c7bec9af-1a96-57d1-98ff-e78881e6a7e8
-- title:
--   Term Pair: mem graph
-- statement:
--   The Term Pair construction uses the mem graph property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TripOfTerms.lean#L86-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/TripOfTerms.lean#L86-L132

import Mathlib
import Definitions.hex_cf.hex_c1.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_FlagPairDefinitePartLattice
import Definitions.hex_8f.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ChartGen
import Definitions.hex_9b.hex_36.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_NormalFormDualOrthogonalLast
import Definitions.hex_0a.hex_ef.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_AdaptSelf
import Definitions.hex_60.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IsHermIsometryGraphModScalarFlagPairIota
import Definitions.hex_13.hex_92.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_FlagFramesSameGradedDefinitePartLatticeEq
import Definitions.hex_83.hex_65.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_EmbeddedDatumOfTermDefiniteSpaceStatement
import Definitions.hex_91.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsDefiniteSpaceIsometryOfAdaptedPairStatement
import Definitions.hex_a4.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_TripOfTerms
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField Formalism.HermitianLatticeCounting.S6 GlobalTheory.HermLat GlobalTheory.DegCnt GlobalTheory.DegAsm
open scoped Pointwise ENNReal Classical
open GlobalTheory GlobalTheory.DegAsm GlobalTheory.DegAsm.TermPair
open GlobalTheory.ModIdent GlobalTheory.DegAsm.AdaptInv
variable {K V W : Type} [Field K] [NumberField K] [StarRing K] [AddCommGroup V] [Module K V]
  [Module (𝓞 K) V] [IsScalarTower (𝓞 K) K V] [AddCommGroup W] [Module K W] [Module (𝓞 K) W] [IsScalarTower (𝓞 K) K W]
  {H : HermSpace K V} {r : ℕ}
omit [NumberField K]

theorem GlobalTheory.DegAsm.TermPair.mem_graph {F G : FlagD H r} {HW : HermSpace K W} {e : W →ₗ[K] V} (he : IsEmb F HW e)
    (hI : ∀ v ∈ F.X, (∀ w ∈ V0 F G, H.B v w = 0) → v ∈ G.X)
    (hlift : ∀ w : V, (∀ a : Fin (r + 1), H.B (F.e a) w = 0) → ∃ x ∈ F.X, ∀ v ∈ V0 F G, H.B v (w - x) = 0)
    {γ : V ≃ₗ[K] V} {h : W ≃ₗ[K] W} (hγ : ∀ a, G.e a = γ (F.e a)) (hh : IsH F G e γ h) (g : ℕ)
    (Λ' : Submodule (𝓞 K) V) (w v : W) :
    (h w, v) ∈ (datOf F G e g (γ • Λ')).2 ↔
      ∃ x ∈ Λ', ∃ m ∈ γ • Λ', e w - x ∈ F.X ∧ e v - (γ x + (g : K) • m) ∈ F.X := by sorry
