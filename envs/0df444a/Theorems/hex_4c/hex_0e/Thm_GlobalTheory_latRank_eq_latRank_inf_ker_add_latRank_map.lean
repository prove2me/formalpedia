-- Prove2me | Theorems.hex_4c.hex_0e.Thm_GlobalTheory_latRank_eq_latRank_inf_ker_add_latRank_map
-- name    : GlobalTheory.latRank_eq_latRank_inf_ker_add_latRank_map
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T03:38:21.917587+00:00
-- url     : https://prove2.me/theorems/4c0eb39d-b165-5125-afd1-44e888db1bf6
-- title:
--   Global Theory: lat Rank eq lat Rank inf ker add lat Rank map
-- statement:
--   The Global Theory construction uses the lat Rank eq lat Rank inf ker add lat Rank map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeRankAdditiveExact.lean#L61-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LatticeRankAdditiveExact.lean#L61-L71

import Definitions.hex_e9.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecJets4
import Definitions.hex_aa.hex_0a.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__MatrixLemma_65ec0581b03e3cb3
import Definitions.hex_86.hex_7b.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__AbsoluteSiegel_820f6195fb592ab8
import Definitions.hex_60.hex_ad.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_PosSemidefOfForallCombination
import Definitions.hex_80.hex_94.Def_ReciprocityTheory_GeometryOfNumbers_LatticeCovolumes_InhabSt
import Definitions.hex_c7.hex_b2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ScaleInto
import Definitions.hex_38.hex_f7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatticeRankAdditiveExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField MeasureTheory ReciprocityTheory.GeometryOfNumbersTheory ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.LieHt
open scoped ComplexOrder
open GlobalTheory.LatRankAdd

theorem GlobalTheory.latRank_eq_latRank_inf_ker_add_latRank_map :
    ∀ (K : Type) [Field K] [NumberField K] (m m' : ℕ) (q : (Fin m → K) →ₗ[K] (Fin m' → K))
      (W : Submodule (𝓞 K) (Fin m → K)),
      latRank K W = latRank K (W ⊓ (LinearMap.ker q).restrictScalars (𝓞 K))
        + latRank K (W.map (q.restrictScalars (𝓞 K))) := by sorry
