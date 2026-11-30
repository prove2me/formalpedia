-- Prove2me | Theorems.hex_9d.hex_08.Thm_LateralTheory_EtaleFoundations_AcycPf_vertex_zero_apply
-- name    : LateralTheory.EtaleFoundations.AcycPf.vertex_zero_apply
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:26:24.436012+00:00
-- url     : https://prove2.me/theorems/9d08195a-b46a-5fce-b16d-0291494efde1
-- title:
--   Acyc Pf: vertex zero apply
-- statement:
--   The Acyc Pf construction uses the vertex zero apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafAcycPf.lean#L27-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/LeafAcycPf.lean#L27-L27

import Definitions.hex_67.hex_e6.Def_Development_EtaleCohomology_TateTwists_EtalePrismAlexanderWhitneyHomotopyOfRelations
import Definitions.hex_40.hex_4f.Def_Development_EtaleCohomology_TateTwists_LeafAcycPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.EtC
noncomputable section
open LateralTheory LateralTheory.EtaleFoundations LateralTheory.EtaleFoundations.AcycPf

theorem LateralTheory.EtaleFoundations.AcycPf.vertex_zero_apply {N : ℕ} (j : Fin 1) : (v0 (N := N)).toOrderHom j = 0 := by sorry

attribute [defeq] LateralTheory.EtaleFoundations.AcycPf.vertex_zero_apply
