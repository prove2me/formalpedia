-- Prove2me | Theorems.hex_bf.hex_a3.Thm_PositivityTheory_RgUd_T_Nil_Orb_BModbound_nabs_mul
-- name    : PositivityTheory.RgUd.T.Nil.Orb.BModbound.nabs_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T09:26:37.936317+00:00
-- url     : https://prove2.me/theorems/bfa32c54-5d3c-4d3f-8cf1-30bf56047f98
-- title:
--   BModbound: nabs mul
-- statement:
--   The BModbound construction uses the nabs mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/OrbitIntegrals/ModulusBounds/NabsPow.lean#L14-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/OrbitIntegrals/ModulusBounds/NabsPow.lean#L14-L16

import Definitions.hex_99.hex_b0.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusBounds_ModulEq
import Definitions.hex_ed.hex_a5.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusBounds_Imports
import Definitions.hex_a5.hex_9f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusBounds_DetSurj
import Definitions.hex_f8.hex_e0.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusBounds_LaurentCoeffZero
import Definitions.hex_96.hex_8f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_OrbitIntegrals_ModulusBounds_NabsPow
import Theorems.hex_8c.hex_05.Thm_GlobalTheory_SplitWeil_Model_nabs_mul
import Theorems.hex_19.hex_f1.Thm_GlobalTheory_SplitWeil_nabs_mul

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Module ValuativeRel MeasureTheory GroundTheory.Automorphic.GLnLocal
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb PositivityTheory.RgUd.T.Nil.Orb.BModbound
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Orb

theorem PositivityTheory.RgUd.T.Nil.Orb.BModbound.nabs_mul {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
    (a b : kˣ) : GlobalTheory.SplitWeil.nabs k (a * b) = GlobalTheory.SplitWeil.nabs k a * GlobalTheory.SplitWeil.nabs k b := by sorry
