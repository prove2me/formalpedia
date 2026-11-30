-- Prove2me | Theorems.hex_7a.hex_5e.Thm_PositivityTheory_RgUd_T_Nil_BasePf_isClosed_Wt
-- name    : PositivityTheory.RgUd.T.Nil.BasePf.isClosed_Wt
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:26:01.091639+00:00
-- url     : https://prove2.me/theorems/7a5ecb79-56ef-5918-b247-e1421fff8e95
-- title:
--   Base Pf: is Closed Wt
-- statement:
--   The Base Pf construction uses the is Closed Wt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/BaseOrbits/IsOpenCball1.lean#L75-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/BaseOrbits/IsOpenCball1.lean#L75-L76

import Definitions.hex_07.hex_cb.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_BaseOrbits_IntOfSm
import Definitions.hex_8a.hex_d7.Def_GroundTheory_AutomorphicForms_GLnLocal
import Definitions.hex_e8.hex_72.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_BaseOrbits_IsOpenCball1
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Topology
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.BasePf
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil ValuativeRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem PositivityTheory.RgUd.T.Nil.BasePf.isClosed_Wt (e : Matrix (Fin n) (Fin n) k) : IsClosed {w : Fin n → k | e *ᵥ w = w} := by sorry
