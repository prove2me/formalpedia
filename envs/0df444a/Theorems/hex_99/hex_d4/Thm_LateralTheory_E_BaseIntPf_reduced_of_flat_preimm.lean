-- Prove2me | Theorems.hex_99.hex_d4.Thm_LateralTheory_E_BaseIntPf_reduced_of_flat_preimm
-- name    : LateralTheory.E.BaseIntPf.reduced_of_flat_preimm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:32:34.228767+00:00
-- url     : https://prove2.me/theorems/99d48131-3ec5-5ea9-a5e5-5cc98d4712fd
-- title:
--   Base Int Pf: reduced of flat preimm
-- statement:
--   The Base Int Pf construction uses the reduced of flat preimm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BaseIntPf.lean#L17-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/BaseIntPf.lean#L17-L23

import Definitions.hex_ed.hex_9e.Def_Development_EtaleCohomology_EtaleSheaves_AlgebraicIntegralClosure
import Definitions.hex_f1.hex_d4.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_EqClosedPointOfNotMemRange
import Definitions.hex_77.hex_26.Def_Development_EtaleCohomology_EtaleSheaves_BaseIntPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Topology
open LateralTheory LateralTheory.E LateralTheory.E.BaseIntPf

theorem LateralTheory.E.BaseIntPf.reduced_of_flat_preimm {X Y : Scheme.{0}} (f : X ⟶ Y) [Flat f] [IsPreimmersion f] [IsReduced Y] :
    IsReduced X := by sorry
