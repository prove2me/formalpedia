-- Prove2me | Theorems.hex_a9.hex_ee.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_adL_inv_adL
-- name    : PositivityTheory.RgUd.T.Nil.Orb.BModbound.adL_inv_adL
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T08:05:09.097443+00:00
-- url     : https://prove2.me/theorems/a9ee7e3b-7010-5383-bab1-d2610e4a84ce
-- title:
--   BModbound: ad L inv ad L
-- statement:
--   The BModbound construction uses the ad L inv ad L property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/OrbitIntegrals/ModulusBounds/EntIntegral.lean#L39-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/OrbitIntegrals/ModulusBounds/EntIntegral.lean#L39-L40

import Definitions.hex_4b.hex_fa.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ZNClosed
import Definitions.hex_49.hex_00.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusBounds_RelIndexEq
import Definitions.hex_34.hex_a9.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusBounds_DetEqOfSurj
import Definitions.hex_0c.hex_e2.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusBounds_IsClosedGz
import Definitions.hex_cc.hex_2b.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusBounds_EntIntegral
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
set_option linter.unusedSectionVars false
open Matrix Module ValuativeRel MeasureTheory GroundTheory.Automorphic.GLnLocal
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb PositivityTheory.RgUd.T.Nil.Orb.BModbound
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem PositivityTheory.RgUd.T.Nil.Orb.BModbound.adL_inv_adL (g : GL (Fin n) k) (y : Matrix (Fin n) (Fin n) k) : g⁻¹.val * (g.val * y * g⁻¹.val) * g.val = y := by sorry
