-- Prove2me | Theorems.hex_79.hex_05.Thm_GlobalTheory_FlagBundle_exists_algHom_of_specializes_genericPoint
-- name    : GlobalTheory.FlagBundle.exists_algHom_of_specializes_genericPoint
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T18:45:58.74475+00:00
-- url     : https://prove2.me/theorems/7905ccd9-5b94-591f-8e61-dcb4eaaa1e6b
-- title:
--   Flag Bundle: exists alg Hom of specializes generic Point
-- statement:
--   The Flag Bundle construction uses the exists alg Hom of specializes generic Point property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAlgHomFunctionFieldOfSpecializesGenericPoi.lean#L12-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsAlgHomFunctionFieldOfSpecializesGenericPoi.lean#L12-L38

import Mathlib
import Definitions.hex_e9.hex_4d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CoBear
import Definitions.hex_bc.hex_20.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsAlgHomFunctionFieldOfSpecializesGenericPoi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.ZH GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.FlagBundle
open Classical
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.FlagBundle

theorem GlobalTheory.FlagBundle.exists_algHom_of_specializes_genericPoint :
    ∀ (F : Type) [Field F] (Y : Var F) (K : Type) [Field K] [Algebra F K] (q : Sp K ⟶ Y.X),
      q (IsLocalRing.closedPoint K) ⤳ genericPoint Y.X → q ≫ Y.str = spMap (algebraMap F K) →
        ∃ ψ : Y.Fn →ₐ[F] K, q = spMap ψ.toRingHom ≫ (ratOf Y).pt := by sorry
