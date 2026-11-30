-- Prove2me | Theorems.hex_6a.hex_c6.Thm_LateralTheory_E_LeafGlueTwoPfQS_compact_pre
-- name    : LateralTheory.E.LeafGlueTwoPfQS.compact_pre
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:12:12.154281+00:00
-- url     : https://prove2.me/theorems/6ac6f01e-333c-5512-b695-03ea9e8da6f3
-- title:
--   Leaf Glue Two Pf QS: compact pre
-- statement:
--   The Leaf Glue Two Pf QS construction uses the compact pre property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueTwoPfQS.lean#L12-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/LeafGlueTwoPfQS.lean#L12-L14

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

theorem LateralTheory.E.LeafGlueTwoPfQS.compact_pre {A D : Scheme.{0}} (e : A ⟶ D) [IsOpenImmersion e] {s : Set D} (hs : IsCompact s)
    (h : s ⊆ Set.range e) : IsCompact (e ⁻¹' s) := by sorry
