-- Prove2me | Theorems.hex_53.hex_b8.Thm_GroundTheory_Global_normOneClassMeasure_univ_ne_zero
-- name    : GroundTheory.Global.normOneClassMeasure_univ_ne_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T22:59:35.423917+00:00
-- url     : https://prove2.me/theorems/53b82535-1c46-587b-808c-6606631ed963
-- title:
--   Global: norm One Class Measure univ ne zero
-- statement:
--   The Global construction uses the norm One Class Measure univ ne zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheoremTrivial.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheoremTrivial.lean#L17-L20

import Mathlib
import Definitions.hex_10.hex_11.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremConj
import Definitions.hex_13.hex_87.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremTrivial
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex
open scoped NumberField.AdeleRing
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup
variable (K)

theorem GroundTheory.Global.normOneClassMeasure_univ_ne_zero : normOneClassMeasure K Set.univ ≠ 0 := by sorry
