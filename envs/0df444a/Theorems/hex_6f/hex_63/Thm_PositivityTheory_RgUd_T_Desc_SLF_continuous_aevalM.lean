-- Prove2me | Theorems.hex_6f.hex_63.Thm_PositivityTheory_RgUd_T_Desc_SLF_continuous_aevalM
-- name    : PositivityTheory.RgUd.T.Desc.SLF.continuous_aevalM
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:56:00.720902+00:00
-- url     : https://prove2.me/theorems/6f63f549-bde2-5a54-b2d9-58d07086badd
-- title:
--   SLF: continuous aeval M
-- statement:
--   The SLF construction uses the continuous aeval M property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/SliceVanishing/T2SpaceCentralizerGroup.lean#L19-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/Descent/SliceVanishing/T2SpaceCentralizerGroup.lean#L19-L22

import Definitions.hex_20.hex_3f.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_ContinuousCj
import Definitions.hex_2f.hex_82.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_Descent_SliceVanishing_T2SpaceCentralizerGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix Polynomial GroundTheory.Automorphic GroundTheory.Automorphic.Whittaker
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc PositivityTheory.RgUd.T.Desc.SLF
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Desc
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] {n : ℕ}

theorem PositivityTheory.RgUd.T.Desc.SLF.continuous_aevalM (P : k[X]) : Continuous fun x : Matrix (Fin n) (Fin n) k => aeval x P := by sorry
