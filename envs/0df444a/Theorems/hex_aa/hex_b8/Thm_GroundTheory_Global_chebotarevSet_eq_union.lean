-- Prove2me | Theorems.hex_aa.hex_b8.Thm_GroundTheory_Global_chebotarevSet_eq_union
-- name    : GroundTheory.Global.chebotarevSet_eq_union
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T07:22:05.1339+00:00
-- url     : https://prove2.me/theorems/aab889ae-6809-51cc-aba5-32f243007972
-- title:
--   Global: chebotarev Set eq union
-- statement:
--   The Global construction uses the chebotarev Set eq union property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/Chebotarev.lean#L186-L196
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/Chebotarev.lean#L186-L196

import Mathlib
import Definitions.hex_2d.hex_ed.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevCount
import Definitions.hex_ff.hex_3a.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevAbelian
import Definitions.hex_72.hex_8b.Def_GroundTheory_GlobalFields_TateThesis_DegreeOneDensity
import Definitions.hex_78.hex_e9.Def_GroundTheory_GlobalFields_TateThesis_Chebotarev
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
open NumberField IsDedekindDomain IntermediateField AdeleBaseChange Filter Topology Set
noncomputable section
universe u
variable {K L : Type u} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem GroundTheory.Global.chebotarevSet_eq_union (C : Set Gal(L/K)) (σ : Gal(L/K)) :
    chebotarevSet C = chebotarevSet (C ∩ {τ | IsConj σ τ}) ∪
      chebotarevSet (C \ {τ | IsConj σ τ}) := by sorry
