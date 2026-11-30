-- Prove2me | Theorems.hex_9c.hex_78.Thm_UpperTheory_V_Pa_BC_mem_span_map_e0ker_of_pair_maps
-- name    : UpperTheory.V.Pa.BC.mem_span_map_e0ker_of_pair_maps
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T13:55:20.999328+00:00
-- url     : https://prove2.me/theorems/9c78fdf8-cc12-5293-a719-e77a839a35d3
-- title:
--   BC: mem span map e0ker of pair maps
-- statement:
--   The BC construction uses the mem span map e0ker of pair maps property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/PatchingBaseChange/MemSpanMapE0kerOfPairMaps.lean#L16-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/PatchingModules/PatchingBaseChange/MemSpanMapE0kerOfPairMaps.lean#L16-L44

import Definitions.hex_14.hex_e4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_AlgebraMapEq
import Definitions.hex_ce.hex_8c.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_ClosureBc
import Definitions.hex_0a.hex_0a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_PairMf
import Definitions.hex_d4.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_StarMap
import Definitions.hex_67.hex_74.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_PatchingModules_PatchingBaseChange_MemSpanMapE0kerOfPairMaps
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open IsLocalRing UpperTheory.V.Alg UpperTheory.V.W UpperTheory.V.Pa
open scoped TensorProduct

theorem UpperTheory.V.Pa.BC.mem_span_map_e0ker_of_pair_maps :
    ∀ (l : ℕ) [Fact l.Prime] (F : GFrame l) (O O' : Type) [CommRing O] [IsLocalRing O] [Finite (ResidueField O)] [CharP (ResidueField O) l] [Algebra ℤ_[l] O] [CommRing O'] [IsLocalRing O'] [Algebra ℤ_[l] O'] (n : ℕ) (r : Resid F O n) (r' : Resid F O' n) (B B' : Type) [CommRing B] [Algebra O B] [IsCO O B] [CommRing B'] [Algebra O' B'] [IsCO O' B'] (u : Pair r B) (u' : Pair r' B') (g : B →+* B') [IsLocalHom g], PhiCond F.G₀ l → (∀ w, r'.Ip w = r.Ip w) → (∀ a : ℤ_[l], g (algebraMap O B (algebraMap ℤ_[l] O a)) = algebraMap O' B' (algebraMap ℤ_[l] O' a)) → u.Maps g u'.D u'.ψ → ∀ z ∈ augmentationIdealKernel u', z ∈ TwoSidedIdeal.span (MonoidAlgebra.mapRingHom F.G₀ g '' augmentationIdealKernel u) := by sorry
