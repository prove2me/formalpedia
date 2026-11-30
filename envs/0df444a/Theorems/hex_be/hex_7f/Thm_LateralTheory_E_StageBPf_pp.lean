-- Prove2me | Theorems.hex_be.hex_7f.Thm_LateralTheory_E_StageBPf_pp
-- name    : LateralTheory.E.StageBPf.pp
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T20:02:42.166729+00:00
-- url     : https://prove2.me/theorems/be7fff5d-8a5e-5865-b26d-4c62d1a413b0
-- title:
--   Stage BPf: pp
-- statement:
--   The Stage BPf construction uses the pp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StageBPf.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/StageBPf.lean#L8-L10

import Definitions.hex_82.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_ProEqvPfA
import Definitions.hex_36.hex_86.Def_Development_EtaleCohomology_EtaleSheaves_StageBPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut LateralTheory.E.ProEqvPf
open LateralTheory LateralTheory.E LateralTheory.E.StageBPf

theorem LateralTheory.E.StageBPf.pp {q : ℕ} {i n : ℤ} {X Y Z : Scheme.{0}} (a : X ⟶ Y) (b : Y ⟶ Z) (x : Ht q (sch.obj Z) n i) :
    pull _ (sch.map a) _ _ (pull _ (sch.map b) _ _ x) = pull _ (sch.map (a ≫ b)) (tw q i) n x := by sorry
