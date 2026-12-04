-- Prove2me | Theorems.hex_6f.hex_a4.Thm_P2M_GroundTheory_Global_Gamma__ne_zero_of_re_pos_3f4701eea084
-- name    : P2M_GroundTheory_Global_Gamma__ne_zero_of_re_pos_3f4701eea084
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T23:02:31.562316+00:00
-- url     : https://prove2.me/theorems/6fa48126-1286-5016-b4e8-dd8c4f59e26b
-- title:
--   P2 M Ground Theory Global Gamma  ne zero of re pos 3f4701eea084: P2 M Ground Theory Global Gamma  ne zero of re pos 3f4701eea084
-- statement:
--   The P2 M Ground Theory Global Gamma  ne zero of re pos 3f4701eea084 construction uses the P2 M Ground Theory Global Gamma  ne zero of re pos 3f4701eea084 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheoremConj.lean#L28-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/HeckeTheoremConj.lean#L28-L32

import Mathlib
import Definitions.hex_a1.hex_d1.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremScaling
import Definitions.hex_d8.hex_ae.Def_GroundTheory_GlobalFields_TateThesis_EulerFactorsInverse
import Definitions.hex_10.hex_11.Def_GroundTheory_GlobalFields_TateThesis_HeckeTheoremConj
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField InfinitePlace IsDedekindDomain MeasureTheory Complex Topology Filter Set
open scoped NumberField.AdeleRing ComplexConjugate Real
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup

theorem P2M_GroundTheory_Global_Gamma__ne_zero_of_re_pos_3f4701eea084 {s : ℂ} (hs : 0 < s.re) : Gammaℂ s ≠ 0 := by sorry

alias «GroundTheory».«Global».«Gammaℂ_ne_zero_of_re_pos» := P2M_GroundTheory_Global_Gamma__ne_zero_of_re_pos_3f4701eea084
