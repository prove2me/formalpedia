-- Prove2me | Theorems.hex_d2.hex_ec.Thm_Formalism_MainNotions_FormalGroupSystem_Pf_th_vp_ne
-- name    : Formalism.MainNotions.FormalGroupSystem.Pf.th_vp_ne
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T19:27:17.58208+00:00
-- url     : https://prove2.me/theorems/d2ec5136-b453-563d-ac51-6e80ad43e1d6
-- title:
--   Pf: th vp ne
-- statement:
--   The Pf construction uses the th vp ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/ExistsAtPiG1EqCPowMulIntegralSeries.lean#L14-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/MultisetValuation/ExistsAtPiG1EqCPowMulIntegralSeries.lean#L14-L21

import Definitions.hex_1f.hex_65.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ExpansionAllPlacesOfPlace
import Definitions.hex_04.hex_ca.Def_Formalism_SharpRestriction_GrowthBounds_MultisetValuation_ExistsAtPiG1EqCPowMulIntegralSeries
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.FormalGroupSystem.Pf
open Formalism.MainNotions.G Formalism.BasicNotions Finset
open Formalism.InvariantFactorPaths.G7 (lgF lamF Gser Aser Aser' AA leadT G1)
variable (p : ℕ) [hp : Fact p.Prime] (K' : Type) [Field K'] [Algebra (K0 p) K']

theorem Formalism.MainNotions.FormalGroupSystem.Pf.th_vp_ne (vp : K') (hvp : vp ^ (p ^ 2 - 1) = (p : K')) : vp ≠ 0 := by sorry
