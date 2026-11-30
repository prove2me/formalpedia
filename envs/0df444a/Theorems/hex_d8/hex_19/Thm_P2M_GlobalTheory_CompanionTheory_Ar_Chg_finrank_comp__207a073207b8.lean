-- Prove2me | Theorems.hex_d8.hex_19.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Chg_finrank_comp__207a073207b8
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Chg_finrank_comp__207a073207b8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:20:09.847658+00:00
-- url     : https://prove2.me/theorems/d8193172-eca7-5554-9d95-7d70fef42051
-- title:
--   P2 M Global Theory Companion Theory Ar Chg finrank comp  207a073207b8: P2 M Global Theory Companion Theory Ar Chg finrank comp  207a073207b8
-- statement:
--   The P2 M Global Theory Companion Theory Ar Chg finrank comp  207a073207b8 construction uses the P2 M Global Theory Companion Theory Ar Chg finrank comp  207a073207b8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MemAbLocusIff.lean#L64-L71
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MemAbLocusIff.lean#L64-L71

import Mathlib
import Definitions.hex_5d.hex_b5.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_IsSmoothHermTrivLine
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_57.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_MemAbLocusIff
import Theorems.hex_0f.hex_0a.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_IsGrpPullback_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar
open ReciprocityTheory.AnForm.M ReciprocityTheory.AnForm.P GlobalTheory.CompanionTheory.Ar.PB GlobalTheory.CompanionTheory.Ar.Chg
open ReciprocityTheory.ChartRestriction.G.AI.I1 (IsBlockMap pullDeg)
open ReciprocityTheory.ChartRestriction.G.AI.I4 (imageZ IsPullHerm)
open GroundTheory.Heights₂.Heights.IndefiniteRowSideFullHecke.Inter (pullHerm)
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.Chg

theorem P2M_GlobalTheory_CompanionTheory_Ar_Chg_finrank_comp__207a073207b8 {A B C : Type} [Field A] [Field B] [Field C] (f : A →+* B) (g : B →+* C) :
    (letI := (g.comp f).toAlgebra; Module.finrank A C) =
      (letI := f.toAlgebra; Module.finrank A B) * (letI := g.toAlgebra; Module.finrank B C) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Chg».«finrank_comp'» := P2M_GlobalTheory_CompanionTheory_Ar_Chg_finrank_comp__207a073207b8
