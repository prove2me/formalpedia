-- Prove2me | Theorems.hex_cd.hex_ae.Thm_PositivityTheory_RgUd_T_Nil_Asm_supp_sub
-- name    : PositivityTheory.RgUd.T.Nil.Asm.supp_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T14:27:38.673616+00:00
-- url     : https://prove2.me/theorems/cdaeadb2-dd88-568e-a008-6b09b659b9ac
-- title:
--   Asm: supp sub
-- statement:
--   The Asm construction uses the supp sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/NilpotentHypotheses/ContinuousLin.lean#L155-L156
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/UnitaryDualProof/CompactOrbits/NilpotentOrbits/NilpotentHypotheses/ContinuousLin.lean#L155-L156

import Definitions.hex_fa.hex_61.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_NilpotentHypotheses_PiZLin
import Definitions.hex_6c.hex_b6.Def_Development_WeilBound_RepresentationTheoryGL_UnitaryDualProof_CompactOrbits_NilpotentOrbits_NilpotentHypotheses_ContinuousLin
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix GroundTheory.Automorphic GroundTheory.Automorphic.Whittaker GlobalTheory.SplitWeil
open PositivityTheory PositivityTheory.RgUd PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil PositivityTheory.RgUd.T.Nil.Asm
open PositivityTheory.RgUd.T PositivityTheory.RgUd.T.Nil
variable (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {k}
variable [CharZero k]

theorem PositivityTheory.RgUd.T.Nil.Asm.supp_sub {n : ℕ} {C : Set (Sp k n)} {ξ η : (Sp k n → ℂ) →ₗ[ℂ] ℂ} (h1 : Supp ξ C) (h2 : Supp η C) (a b : ℂ) :
    Supp (a • ξ - b • η) C := by sorry
