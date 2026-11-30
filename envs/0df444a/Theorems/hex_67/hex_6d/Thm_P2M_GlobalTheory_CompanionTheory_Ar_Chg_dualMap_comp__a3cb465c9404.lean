-- Prove2me | Theorems.hex_67.hex_6d.Thm_P2M_GlobalTheory_CompanionTheory_Ar_Chg_dualMap_comp__a3cb465c9404
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_Chg_dualMap_comp__a3cb465c9404
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T14:20:09.962321+00:00
-- url     : https://prove2.me/theorems/676d78e7-52bf-5119-b4c4-95f6564dcea3
-- title:
--   P2 M Global Theory Companion Theory Ar Chg dual Map comp  a3cb465c9404: P2 M Global Theory Companion Theory Ar Chg dual Map comp  a3cb465c9404
-- statement:
--   The P2 M Global Theory Companion Theory Ar Chg dual Map comp  a3cb465c9404 construction uses the P2 M Global Theory Companion Theory Ar Chg dual Map comp  a3cb465c9404 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MemAbLocusIff.lean#L60-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/MemAbLocusIff.lean#L60-L62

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

theorem P2M_GlobalTheory_CompanionTheory_Ar_Chg_dualMap_comp__a3cb465c9404 {A B C : Type} [CommRing A] [CommRing B] [CommRing C] (f : A →+* B) (g : B →+* C) :
    dualMap (g.comp f) = (dualMap g).comp (dualMap f) := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«Chg».«dualMap_comp'» := P2M_GlobalTheory_CompanionTheory_Ar_Chg_dualMap_comp__a3cb465c9404
