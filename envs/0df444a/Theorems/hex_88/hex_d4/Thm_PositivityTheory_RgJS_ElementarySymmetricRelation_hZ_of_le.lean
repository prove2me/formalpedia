-- Prove2me | Theorems.hex_88.hex_d4.Thm_PositivityTheory_RgJS_ElementarySymmetricRelation_hZ_of_le
-- name    : PositivityTheory.RgJS.ElementarySymmetricRelation.hZ_of_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-30T15:33:50.911966+00:00
-- url     : https://prove2.me/theorems/88d437fb-1582-5bd2-8eeb-3a5882be50e8
-- title:
--   Elementary Symmetric Relation: h Z of le
-- statement:
--   The Elementary Symmetric Relation construction uses the h Z of le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/ProductCoefficients/ElementaryRelationOfGenerating.lean#L79-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/JacquetShalikaBounds/CauchyIdentity/ProductCoefficients/ElementaryRelationOfGenerating.lean#L79-L82

import Definitions.hex_cf.hex_9b.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_SchurJT
import Definitions.hex_6d.hex_f2.Def_Development_WeilBound_RepresentationTheoryGL_JacquetShalikaBounds_CauchyIdentity_ProductCoefficients_ElementaryRelationOfGenerating
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Finset PowerSeries
open PositivityTheory PositivityTheory.RgJS
open PositivityTheory.RgJS.ElementarySymmetricRelation
variable {m : ℕ}

theorem PositivityTheory.RgJS.ElementarySymmetricRelation.hZ_of_le (α : Fin m → ℂ) {p r : ℕ} (h : r ≤ p) : hZ ((p : ℤ) - r) α = hN (p - r) α := by sorry
