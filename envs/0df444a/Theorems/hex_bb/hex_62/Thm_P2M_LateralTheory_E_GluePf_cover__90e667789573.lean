-- Prove2me | Theorems.hex_bb.hex_62.Thm_P2M_LateralTheory_E_GluePf_cover__90e667789573
-- name    : P2M_LateralTheory_E_GluePf_cover__90e667789573
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T20:24:45.227394+00:00
-- url     : https://prove2.me/theorems/bb62169b-028e-502d-a765-0efaa32f5347
-- title:
--   P2 M Lateral Theory E Glue Pf cover  90e667789573: P2 M Lateral Theory E Glue Pf cover  90e667789573
-- statement:
--   The P2 M Lateral Theory E Glue Pf cover  90e667789573 construction uses the P2 M Lateral Theory E Glue Pf cover  90e667789573 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GluePf.lean#L64-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/GluePf.lean#L64-L67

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

theorem P2M_LateralTheory_E_GluePf_cover__90e667789573 {X : Scheme.{0}} (O1 O2 : X.Opens) (hc : ∀ p, p ∈ O1 ∨ p ∈ O2) :
    Set.range O1.ι ∪ Set.range O2.ι = Set.univ := by sorry

alias «LateralTheory».«E».«GluePf».«cover'» := P2M_LateralTheory_E_GluePf_cover__90e667789573
