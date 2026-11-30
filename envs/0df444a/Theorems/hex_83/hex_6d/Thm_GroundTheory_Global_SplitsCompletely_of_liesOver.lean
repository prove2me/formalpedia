-- Prove2me | Theorems.hex_83.hex_6d.Thm_GroundTheory_Global_SplitsCompletely_of_liesOver
-- name    : GroundTheory.Global.SplitsCompletely.of_liesOver
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:47:14.021643+00:00
-- url     : https://prove2.me/theorems/836dd72c-e43e-490b-ba0b-d77e2f884454
-- title:
--   Splits Completely: of lies Over
-- statement:
--   The Splits Completely construction uses the of lies Over property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SplittingFromInequality/Galois.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/SplittingFromInequality/Galois.lean#L17-L24

import Mathlib
import Definitions.hex_03.hex_b5.Def_GroundTheory_GlobalFields_SplittingFromInequality
import Definitions.hex_b6.hex_65.Def_GroundTheory_GlobalFields_SplittingFromInequality_Galois
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open GroundTheory GroundTheory.Global
open IsDedekindDomain NumberField Filter Module AdeleBaseChange
noncomputable section
variable {K K' L : Type*} [Field K] [NumberField K] [Field K'] [NumberField K'] [Field L]
  [NumberField L] [Algebra K K'] [Algebra K' L] [Algebra K L] [IsScalarTower K K' L]
omit [NumberField K] [NumberField L]

theorem GroundTheory.Global.SplitsCompletely.of_liesOver {v : HeightOneSpectrum (𝓞 K)} (hv : SplitsCompletely L v)
    (v' : HeightOneSpectrum (𝓞 K')) [v'.asIdeal.LiesOver v.asIdeal] : SplitsCompletely L v' := by sorry
