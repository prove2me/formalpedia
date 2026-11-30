-- Prove2me | Theorems.hex_92.hex_68.Thm_GroundTheory_Global_AdeleBaseChange_localCoord_algebraMap
-- name    : GroundTheory.Global.AdeleBaseChange.localCoord_algebraMap
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-25T03:15:10.875008+00:00
-- url     : https://prove2.me/theorems/92687446-4d58-4a32-a5e4-e7c0000096c8
-- title:
--   Adele Base Change: local Coord algebra Map
-- statement:
--   The Adele Base Change construction uses the local Coord algebra Map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Adele/BaseChange/FiniteCoord.lean#L61-L69
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/Adele/BaseChange/FiniteCoord.lean#L61-L69

import Mathlib
import Definitions.hex_16.hex_90.Def_GroundTheory_GlobalFields_Adele_BaseChange_FiniteMap
import Definitions.hex_2a.hex_2b.Def_GroundTheory_GlobalFields_Adele_BaseChange_FiniteCoord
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
open IsDedekindDomain NumberField TensorProduct Module Filter Topology
open scoped RestrictedProduct
noncomputable section
open GroundTheory.Global.AdeleBaseChange
open SemiLocal
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
variable {ι : Type*} [Fintype ι] [DecidableEq ι] (b : Basis ι K L)
omit [Fintype ι] [DecidableEq ι]

theorem GroundTheory.Global.AdeleBaseChange.localCoord_algebraMap (v : HeightOneSpectrum (𝓞 K)) (i : ι) (l : L) :
    localCoord b v i (algebraMap L (CompletionsOver L v) l) =
      algebraMap K (v.adicCompletion K) (b.repr l i) := by sorry
