-- Prove2me | Theorems.hex_b8.hex_23.Thm_GroundTheory_Global_norm_artinTerm_le
-- name    : GroundTheory.Global.norm_artinTerm_le
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T22:48:20.570545+00:00
-- url     : https://prove2.me/theorems/b823a5c1-874c-53cc-a7e1-9ab69e4de16d
-- title:
--   Global: norm artin Term le
-- statement:
--   The Global construction uses the norm artin Term le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Series.lean#L133-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Artin/Series.lean#L133-L157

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

theorem GroundTheory.Global.norm_artinTerm_le (f : Gal(L/K) → ℂ) {C : ℝ} (hC : ∀ g, ‖f g‖ ≤ C) {s : ℂ} {σ : ℝ}
    (hσ : 1 ≤ σ) (hσs : σ ≤ s.re) (v : HeightOneSpectrum (𝓞 K)) (m : ℕ) :
    ‖artinTerm K L f s v m‖ ≤ 2 * C * (Ideal.absNorm v.asIdeal : ℝ) ^ (-σ) * (1 / 2) ^ m := by sorry
