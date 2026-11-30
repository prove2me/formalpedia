-- Prove2me | Theorems.hex_b8.hex_3f.Thm_LateralTheory_E_DegreeZeroGenerators_free_etale_sheaf_zmod_representable_generates
-- name    : LateralTheory.E.DegreeZeroGenerators.free_etale_sheaf_zmod_representable_generates
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:01:29.25953+00:00
-- url     : https://prove2.me/theorems/b83f93b9-dfe6-50bb-8c9c-02c2492adb62
-- title:
--   Degree Zero Generators: free etale sheaf zmod representable generates
-- statement:
--   The Degree Zero Generators construction uses the free etale sheaf zmod representable generates property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DegreeZeroGenerators.lean#L62-L91
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/DegreeZeroGenerators.lean#L62-L91

import Definitions.hex_ec.hex_16.Def_Development_EtaleCohomology_EtaleSheaves_ZeroSheafMaps_EtaleSheafMapZeroOfLocallyZeroOnFreeSheafGenerat
import Definitions.hex_6b.hex_ef.Def_Development_EtaleCohomology_EtaleSheaves_DegreeZeroGenerators
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite
open LateralTheory LateralTheory.E LateralTheory.E.DegreeZeroGenerators
open LateralTheory.E.EtaleTopologySheaves LateralTheory.E.LeafDegCut LateralTheory.E.LeafShMapZeroPf LateralTheory.E.LeafShMapZeroPf.Gen

theorem LateralTheory.E.DegreeZeroGenerators.free_etale_sheaf_zmod_representable_generates : EtaleSheafMapZeroOfLocallyZeroOnFreeSheafGenerators := by sorry
