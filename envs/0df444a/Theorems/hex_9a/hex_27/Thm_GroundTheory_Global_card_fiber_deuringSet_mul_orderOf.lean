-- Prove2me | Theorems.hex_9a.hex_27.Thm_GroundTheory_Global_card_fiber_deuringSet_mul_orderOf
-- name    : GroundTheory.Global.card_fiber_deuringSet_mul_orderOf
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T08:17:28.962126+00:00
-- url     : https://prove2.me/theorems/9a278f3a-e4ef-592b-9a68-9205d67b8dc6
-- title:
--   Global: card fiber deuring Set mul order Of
-- statement:
--   The Global construction uses the card fiber deuring Set mul order Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/ChebotarevCount.lean#L142-L225
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/GlobalFields/TateThesis/ChebotarevCount.lean#L142-L225

import Mathlib
import Definitions.hex_9a.hex_5f.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevFrobenius
import Definitions.hex_f0.hex_89.Def_GroundTheory_GlobalFields_KummerTheory_Splitting
import Definitions.hex_2d.hex_ed.Def_GroundTheory_GlobalFields_TateThesis_ChebotarevCount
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
open NumberField IsDedekindDomain IntermediateField AdeleBaseChange
open scoped Pointwise
noncomputable section
variable {K L : Type*} [Field K] [NumberField K] [Field L] [NumberField L] [Algebra K L]
  [IsGalois K L]

theorem GroundTheory.Global.card_fiber_deuringSet_mul_orderOf (σ : Gal(L/K)) {v : HeightOneSpectrum (𝓞 K)}
    (hv : v ∈ chebotarevSet {τ : Gal(L/K) | IsConj σ τ}) :
    Nat.card {u // u ∈ deuringSet σ ∧ HeightOneSpectrum.under (𝓞 K) u = v} * orderOf σ =
      Nat.card (Subgroup.centralizer {σ}) := by sorry
