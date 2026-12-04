-- Prove2me | Theorems.hex_53.hex_29.Thm_GroundTheory_Global_summable_norm_artinTerm
-- name    : GroundTheory.Global.summable_norm_artinTerm
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:52.05771+00:00
-- url     : https://prove2.me/theorems/53298245-7a4e-54f7-99a7-d801c7f5e9d7
-- title:
--   Global: summable norm artin Term
-- statement:
--   The Global construction uses the summable norm artin Term property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Series.lean#L180-L185
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Series.lean#L180-L185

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

theorem GroundTheory.Global.summable_norm_artinTerm (f : Gal(L/K) → ℂ) {s : ℂ} (hs : 1 < s.re) :
    Summable fun p : HeightOneSpectrum (𝓞 K) × ℕ => ‖artinTerm K L f s p.1 p.2‖ := by sorry
