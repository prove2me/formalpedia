-- Prove2me | Theorems.hex_65.hex_6c.Thm_DiscreteGroups_sglob_DzRed_torusPow_const_comm
-- name    : DiscreteGroups.sglob.DzRed.torusPow_const_comm
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:29:48.658691+00:00
-- url     : https://prove2.me/theorems/656cb7d6-b9d2-57fe-a31f-1ba4b1d9e873
-- title:
--   Dz Red: torus Pow const comm
-- statement:
--   The Dz Red construction uses the torus Pow const comm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedMat.lean#L33-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedMat.lean#L33-L36

import Mathlib
import Definitions.hex_cf.hex_19.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedTil
import Definitions.hex_15.hex_a3.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedSupp
import Definitions.hex_6d.hex_5f.Def_Development_DiscreteGroups_GlobalIrreducibility_DzRedMat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GlobalTheory.SmGL GlobalTheory.Whittaker GlobalTheory.LocLanglands GroundTheory.Automorphic
open DiscreteGroups DiscreteGroups.sglob DiscreteGroups.sglob.DzRed
variable {K : Type} [Field K] [ValuativeRel K] [TopologicalSpace K] [IsNonarchimedeanLocalField K]

theorem DiscreteGroups.sglob.DzRed.torusPow_const_comm {n : ℕ} (c : ℤ) (y : GL (Fin n) K) :
    Iwasawa.torusPow K n (fun _ => c) * y = y * Iwasawa.torusPow K n (fun _ => c) := by sorry
