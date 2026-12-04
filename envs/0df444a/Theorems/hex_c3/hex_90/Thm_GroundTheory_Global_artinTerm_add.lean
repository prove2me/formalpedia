-- Prove2me | Theorems.hex_c3.hex_90.Thm_GroundTheory_Global_artinTerm_add
-- name    : GroundTheory.Global.artinTerm_add
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:54.690245+00:00
-- url     : https://prove2.me/theorems/c3905b9d-fb49-5b3f-aa9c-254027894a93
-- title:
--   Global: artin Term add
-- statement:
--   The Global construction uses the artin Term add property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Series.lean#L256-L258
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Series.lean#L256-L258

import Mathlib
import Definitions.hex_6c.hex_cc.Def_GroundTheory_GlobalFields_Artin_MemInvariantsCompSubtypeIff
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_b6.hex_60.Def_GroundTheory_GlobalFields_TateThesis_NonvanishingPrimes
import Definitions.hex_f7.hex_cf.Def_GroundTheory_GlobalFields_Artin_Series
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
noncomputable section
open IsDedekindDomain NumberField Filter Topology ComplexConjugate
open GroundTheory GroundTheory.Global
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem GroundTheory.Global.artinTerm_add (f₁ f₂ : Gal(L/K) → ℂ) (s : ℂ) (v : HeightOneSpectrum (𝓞 K)) (m : ℕ) :
    artinTerm K L (f₁ + f₂) s v m = artinTerm K L f₁ s v m + artinTerm K L f₂ s v m := by sorry
