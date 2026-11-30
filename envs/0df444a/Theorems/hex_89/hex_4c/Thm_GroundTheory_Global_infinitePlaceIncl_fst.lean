-- Prove2me | Theorems.hex_89.hex_4c.Thm_GroundTheory_Global_infinitePlaceIncl_fst
-- name    : GroundTheory.Global.infinitePlaceIncl_fst
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T03:45:10.340365+00:00
-- url     : https://prove2.me/theorems/894ce22a-68ea-4d54-aaed-235b72a1f83a
-- title:
--   Global: infinite Place Incl fst
-- statement:
--   The Global construction uses the infinite Place Incl fst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L88-L90
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/AdelicCharLocal.lean#L88-L90

import Mathlib
import Definitions.hex_7a.hex_53.Def_GroundTheory_GlobalFields_TateThesis_AdelicChar
import Definitions.hex_bb.hex_42.Def_GroundTheory_GlobalFields_TateThesis_AdelicCharLocal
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
open NumberField NumberField.InfinitePlace NumberField.InfinitePlace.Completion IsDedekindDomain
  IsDedekindDomain.HeightOneSpectrum Topology Filter
open scoped NumberField.AdeleRing RestrictedProduct FourierTransform
noncomputable section
variable {K : Type*} [Field K] [NumberField K]
open Classical

theorem GroundTheory.Global.infinitePlaceIncl_fst (w : InfinitePlace K) (z : w.Completion) (u : InfinitePlace K) :
    (infinitePlaceIncl w z).1 u = Pi.single (M := fun u : InfinitePlace K => u.Completion) w z u := by sorry
