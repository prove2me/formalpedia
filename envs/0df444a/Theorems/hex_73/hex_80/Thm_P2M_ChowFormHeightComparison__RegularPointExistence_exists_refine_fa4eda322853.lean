-- Prove2me | Theorems.hex_73.hex_80.Thm_P2M_ChowFormHeightComparison__RegularPointExistence_exists_refine_fa4eda322853
-- name    : P2M_ChowFormHeightComparison__RegularPointExistence_exists_refine_fa4eda322853
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T01:51:47.116274+00:00
-- url     : https://prove2.me/theorems/73802783-3d34-506a-a5be-864486ff8976
-- title:
--   P2 M Chow Form Height Comparison  Regular Point Existence exists refine fa4eda322853: P2 M Chow Form Height Comparison  Regular Point Existence exists refine fa4eda322853
-- statement:
--   The P2 M Chow Form Height Comparison  Regular Point Existence exists refine fa4eda322853 construction uses the P2 M Chow Form Height Comparison  Regular Point Existence exists refine fa4eda322853 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemOfForallValuationSubring.lean#L23-L99
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/MinimalPrimeDimensions/MemOfForallValuationSubring.lean#L23-L99

import Mathlib
import Definitions.hex_4a.hex_92.Def_Development_WeilBound_CoreStatements_MinimalPrimeDimensions_MemOfForallValuationSubring
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
open ChowFormHeightComparison₂ ChowFormHeightComparison₂.RegularPointExistence

theorem P2M_ChowFormHeightComparison__RegularPointExistence_exists_refine_fa4eda322853 {K Ω : Type} [Field K] [NumberField K] [Field Ω] [Algebra K Ω] (O : ValuationSubring Ω)
    (hO : ∀ a : 𝓞 K, algebraMap K Ω (a : K) ∈ O) :
    ∃ (la : HeightOneSpectrum (𝓞 K)) (O' : ValuationSubring Ω), O' ≤ O ∧
      (∀ a : 𝓞 K, O'.valuation (algebraMap K Ω (a : K)) ≤ 1) ∧
      ∀ a ∈ la.asIdeal, O'.valuation (algebraMap K Ω (a : K)) < 1 := by sorry

alias «ChowFormHeightComparison₂».«RegularPointExistence».«exists_refine» := P2M_ChowFormHeightComparison__RegularPointExistence_exists_refine_fa4eda322853
