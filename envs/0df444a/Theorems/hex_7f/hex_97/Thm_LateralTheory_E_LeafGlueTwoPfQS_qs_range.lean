-- Prove2me | Theorems.hex_7f.hex_97.Thm_LateralTheory_E_LeafGlueTwoPfQS_qs_range
-- name    : LateralTheory.E.LeafGlueTwoPfQS.qs_range
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T20:11:46.87608+00:00
-- url     : https://prove2.me/theorems/7f97e193-abb3-56ca-ba5e-637ff77c69d4
-- title:
--   Leaf Glue Two Pf QS: qs range
-- statement:
--   The Leaf Glue Two Pf QS construction uses the qs range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueTwoPfQS.lean#L8-L10
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueTwoPfQS.lean#L8-L10

import Definitions.hex_2c.hex_e4.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueTwoPfFP
import Definitions.hex_1e.hex_dc.Def_Development_EtaleCohomology_EtaleSheaves_LeafGlueTwoPfQS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Topology GlobalTheory.GlueModels LateralTheory.E.LeafGlueTwoPfFP
open LateralTheory LateralTheory.E LateralTheory.E.LeafGlueTwoPfQS

theorem LateralTheory.E.LeafGlueTwoPfQS.qs_range {A D : Scheme.{0}} (e : A ⟶ D) [IsOpenImmersion e] [QuasiSeparatedSpace A] :
    IsQuasiSeparated (Set.range e) := by sorry
