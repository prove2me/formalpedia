-- Prove2me | Theorems.hex_55.hex_3c.Thm_PositivityTheory_HtPt_Gh_mem_eig
-- name    : PositivityTheory.HtPt.Gh.mem_eig
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:21:10.55189+00:00
-- url     : https://prove2.me/theorems/553c9dc4-ecb7-43c6-aaf4-f5e2e2d8e8b7
-- title:
--   Gh: mem eig
-- statement:
--   The Gh construction uses the mem eig property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GhModelAlg.lean#L11-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GhModelAlg.lean#L11-L14

import Mathlib
import Definitions.hex_c5.hex_e1.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LatNormGrLatNeZeroOfSpan
import Definitions.hex_1e.hex_d0.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_LieModel
import Definitions.hex_cb.hex_ef.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GhModelAlg
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gh
open Module NumberField GlobalTheory.CompanionTheory.Ar

theorem PositivityTheory.HtPt.Gh.mem_eig {R V O : Type} [CommRing R] [AddCommGroup V] [Module R V] [CommRing O]
    {ρ : O →+* Module.End R V} {χ : O →+* R} {x : V} :
    x ∈ GlobalTheory.CompanionTheory.Ar.eigSp ρ χ ↔ ∀ a, ρ a x = χ a • x := by sorry
