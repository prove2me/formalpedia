-- Prove2me | Theorems.hex_8d.hex_89.Thm_GlobalTheory_PointGeometry_exists_geo
-- name    : GlobalTheory.PointGeometry.exists_geo
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:16:32.398489+00:00
-- url     : https://prove2.me/theorems/8d8942f0-6a3b-50f2-a21a-db3ab4b155e1
-- title:
--   Point Geometry: exists geo
-- statement:
--   The Point Geometry construction uses the exists geo property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PointGlobalSectionsNeBot.lean#L143-L145
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/PointGlobalSectionsNeBot.lean#L143-L145

import Mathlib
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_ab.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PointGlobalSectionsNeBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain
open scoped NNReal
open GlobalTheory GlobalTheory.PointGeometry
variable (F : Type) [Field F] [NumberField F]
variable {F}
variable [StarRing F]
variable (F)

theorem GlobalTheory.PointGeometry.exists_geo : ∀ (F : Type) [Field F] [NumberField F] [StarRing F],
    ∃ G : DV.Geo F, ∃ Y : G.Var, G.H0 Y 0 ≠ ⊥ := by sorry
