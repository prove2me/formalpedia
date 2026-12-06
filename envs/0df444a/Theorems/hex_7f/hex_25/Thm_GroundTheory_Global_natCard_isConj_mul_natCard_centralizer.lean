-- Prove2me | Theorems.hex_7f.hex_25.Thm_GroundTheory_Global_natCard_isConj_mul_natCard_centralizer
-- name    : GroundTheory.Global.natCard_isConj_mul_natCard_centralizer
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:22:38.674406+00:00
-- url     : https://prove2.me/theorems/7f255e9d-5afb-5b6d-ab8f-3d740f115ca1
-- title:
--   Global: nat Card is Conj mul nat Card centralizer
-- statement:
--   The Global construction uses the nat Card is Conj mul nat Card centralizer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/Chebotarev.lean#L69-L83
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/Chebotarev.lean#L69-L83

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
variable {G : Type*} [Group G]

theorem GroundTheory.Global.natCard_isConj_mul_natCard_centralizer (σ : G) :
    Nat.card {τ : G | IsConj σ τ} * Nat.card (Subgroup.centralizer {σ}) = Nat.card G := by sorry
