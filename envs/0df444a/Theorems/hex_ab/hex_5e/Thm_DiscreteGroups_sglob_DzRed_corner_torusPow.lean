-- Prove2me | Theorems.hex_ab.hex_5e.Thm_DiscreteGroups_sglob_DzRed_corner_torusPow
-- name    : DiscreteGroups.sglob.DzRed.corner_torusPow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T01:44:29.352355+00:00
-- url     : https://prove2.me/theorems/ab5ed462-b1de-55fc-a27d-457dd680a2b2
-- title:
--   Dz Red: corner torus Pow
-- statement:
--   The Dz Red construction uses the corner torus Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedMat.lean#L13-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/DiscreteGroups/GlobalIrreducibility/DzRedMat.lean#L13-L20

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

theorem DiscreteGroups.sglob.DzRed.corner_torusPow {m : ℕ} (d : Fin m → ℤ) :
    corner (Iwasawa.torusPow K m d) = Iwasawa.torusPow K (m + 1) (Fin.snoc d 0) := by sorry
