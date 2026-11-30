-- Prove2me | Theorems.hex_90.hex_a9.Thm_GroundTheory_Global_exists_mem_idealFiniteAdeles
-- name    : GroundTheory.Global.exists_mem_idealFiniteAdeles
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T03:44:53.315677+00:00
-- url     : https://prove2.me/theorems/90a9de59-ee61-52dc-8591-398b5b8f2f88
-- title:
--   Global: exists mem ideal Finite Adeles
-- statement:
--   The Global construction uses the exists mem ideal Finite Adeles property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaFinite.lean#L291-L310
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/GlobalZetaFinite.lean#L291-L310

import Mathlib
import Definitions.hex_5c.hex_f4.Def_GroundTheory_GlobalFields_TateThesis_IdeleMeasureCosets
import Definitions.hex_1a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_HeckeLFunction
import Definitions.hex_2d.hex_6b.Def_GroundTheory_GlobalFields_TateThesis_SchwartzBruhatFinite
import Definitions.hex_80.hex_b2.Def_GroundTheory_GlobalFields_TateThesis_GlobalZetaFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
set_option synthInstance.maxHeartbeats 400000
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Topology Filter MeasureTheory
open scoped NumberField.AdeleRing ENNReal NNReal nonZeroDivisors
open GroundTheory GroundTheory.Global
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open IdeleGroup WithZero

theorem GroundTheory.Global.exists_mem_idealFiniteAdeles (a : FiniteAdeleRing (𝓞 K) K) :
    ∃ J : (FractionalIdeal (𝓞 K)⁰ K)ˣ, a ∈ idealFiniteAdeles J := by sorry
