-- Prove2me | Theorems.hex_cd.hex_95.Thm_P2M_LateralTheory_E_GluePf_two_glue__f2e73ca7b986
-- name    : P2M_LateralTheory_E_GluePf_two_glue__f2e73ca7b986
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:31:21.785428+00:00
-- url     : https://prove2.me/theorems/cd95a6f5-ee9b-4f5d-8156-6d70aa6b36ec
-- title:
--   P2 M Lateral Theory E Glue Pf two glue  f2e73ca7b986: P2 M Lateral Theory E Glue Pf two glue  f2e73ca7b986
-- statement:
--   The P2 M Lateral Theory E Glue Pf two glue  f2e73ca7b986 construction uses the P2 M Lateral Theory E Glue Pf two glue  f2e73ca7b986 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GluePf.lean#L109-L115
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GluePf.lean#L109-L115

import Definitions.hex_82.hex_fd.Def_Development_EtaleCohomology_EtaleSheaves_ProEqvPfA
import Definitions.hex_50.hex_23.Def_Development_EtaleCohomology_EtaleSheaves_GluePf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC LateralTheory.E.t_E2Cut LateralTheory.E.CoverCut LateralTheory.E.ProEqvPf
open LateralTheory LateralTheory.E LateralTheory.E.GluePf

theorem P2M_LateralTheory_E_GluePf_two_glue__f2e73ca7b986 (hM : MV) (H : Hyp) (q : ℕ) (i : ℤ) {X : Scheme.{0}} (O1 O2 : X.Opens) (hd : ∀ p, p ∈ O1 → p ∉ O2)
    (hc : ∀ p, p ∈ O1 ∨ p ∈ O2) (n : ℤ) (a : Ht q (sch.obj O1) n i) (b : Ht q (sch.obj O2) n i) :
    ∃ x : Ht q (sch.obj X) n i, pull _ (sch.map O1.ι) _ _ x = a ∧ pull _ (sch.map O2.ι) _ _ x = b := by sorry

alias «LateralTheory».«E».«GluePf».«two_glue'» := P2M_LateralTheory_E_GluePf_two_glue__f2e73ca7b986
