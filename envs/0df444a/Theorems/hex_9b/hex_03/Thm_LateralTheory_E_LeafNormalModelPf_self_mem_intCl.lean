-- Prove2me | Theorems.hex_9b.hex_03.Thm_LateralTheory_E_LeafNormalModelPf_self_mem_intCl
-- name    : LateralTheory.E.LeafNormalModelPf.self_mem_intCl
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T19:52:30.110372+00:00
-- url     : https://prove2.me/theorems/9b031e2a-d208-504c-afa4-90dea29ca400
-- title:
--   Leaf Normal Model Pf: self mem int Cl
-- statement:
--   The Leaf Normal Model Pf construction uses the self mem int Cl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNormalModelPf.lean#L49-L50
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafNormalModelPf.lean#L49-L50

import Definitions.hex_5c.hex_5e.Def_Development_EtaleCohomology_EtaleSheaves_LeafModelCurveCut
import Definitions.hex_a2.hex_ea.Def_Development_EtaleCohomology_EtaleSheaves_LeafNormalModelPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite LateralTheory.E.E4
open LateralTheory LateralTheory.E LateralTheory.E.LeafNormalModelPf

theorem LateralTheory.E.LeafNormalModelPf.self_mem_intCl {Ω L : Type} [Field Ω] [Field L] [Algebra Ω L] (u : L) : u ∈ intCl Ω u := by sorry
