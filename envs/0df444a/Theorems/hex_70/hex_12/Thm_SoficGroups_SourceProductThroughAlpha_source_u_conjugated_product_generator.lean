-- Prove2me | Theorems.hex_70.hex_12.Thm_SoficGroups_SourceProductThroughAlpha_source_u_conjugated_product_generator
-- name    : SoficGroups.SourceProductThroughAlpha.source_u_conjugated_product_generator
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-10-19T10:56:33.785013+00:00
-- url     : https://prove2.me/theorems/7012cd03-e5c5-484c-9fe8-24253bf26f1f
-- title:
--   SoficGroups.SourceProductThroughAlpha.source_u_conjugated_product_generator
-- source:
--   https://github.com/openai/ten-proofs/tree/94bc0feb6a9ff12c7d31d6de640a725c9d43d2b6 | NonSoficGroup | external Lean 4.33.1 validation; bundle SHA256 e4e7c115f408742b878c14f4769b505077b1d17e709feeb80a84df8bd512b1c7

import Mathlib
import Definitions.hex_55.hex_eb.Def_NonSoficGroup
set_option autoImplicit true
noncomputable section
open SoficGroups
open SoficGroups.SourceProductThroughAlpha
open Filter Topology
open scoped BigOperators

theorem SoficGroups.SourceProductThroughAlpha.source_u_conjugated_product_generator
    (g : SoficGroups.prefixElementaryGroup
      SoficGroups.alphaPrefixCode) :
    SoficGroups.ThompsonPrefixInsertion.sourceCompressedLocalProductEmbedding
        (sourceCompressionUAlphaEquiv g, 1) =
      SoficGroups.SourceBothCompressionNormalization.sourceCompressionUElement *
        SoficGroups.SourceGeneratedWordCrossing.sourceAlphaInclusion g *
          (SoficGroups.SourceBothCompressionNormalization.sourceCompressionUElement)⁻¹ := by sorry
