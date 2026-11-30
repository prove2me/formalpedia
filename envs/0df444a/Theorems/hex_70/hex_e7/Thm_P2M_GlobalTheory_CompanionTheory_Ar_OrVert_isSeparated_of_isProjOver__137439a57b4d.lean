-- Prove2me | Theorems.hex_70.hex_e7.Thm_P2M_GlobalTheory_CompanionTheory_Ar_OrVert_isSeparated_of_isProjOver__137439a57b4d
-- name    : P2M_GlobalTheory_CompanionTheory_Ar_OrVert_isSeparated_of_isProjOver__137439a57b4d
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T14:04:27.339813+00:00
-- url     : https://prove2.me/theorems/70e7bafe-ec8f-583b-acaa-ad0ace4f44a5
-- title:
--   P2 M Global Theory Companion Theory Ar Or Vert is Separated of is Proj Over  137439a57b4d: P2 M Global Theory Companion Theory Ar Or Vert is Separated of is Proj Over  137439a57b4d
-- statement:
--   The P2 M Global Theory Companion Theory Ar Or Vert is Separated of is Proj Over  137439a57b4d construction uses the P2 M Global Theory Companion Theory Ar Or Vert is Separated of is Proj Over  137439a57b4d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCompCompareGeneric.lean#L69-L75
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/GeometryProofs/HodgeCompCompareGeneric.lean#L69-L75

import Mathlib
import Definitions.hex_c9.hex_00.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_DomBy
import Definitions.hex_b2.hex_f7.Def_Development_AutomorphicSpectrum_Definitions_DivisibilityTowers_GoodOrigin
import Definitions.hex_f1.hex_68.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_SlopeBoundSt
import Definitions.hex_61.hex_9e.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_ArchBetween
import Definitions.hex_eb.hex_ac.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_IntegralClosureHeightEqOneOfLiesOver
import Definitions.hex_54.hex_2d.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_FlagLabelBasesExist
import Definitions.hex_e2.hex_7b.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_NotIsGenericFlagSelf
import Definitions.hex_4b.hex_be.Def_Development_AutomorphicSpectrum_Definitions_GlobalGeometry_GlueApplyOfNotInFibre
import Definitions.hex_42.hex_1a.Def_Development_AutomorphicSpectrum_Proofs_GeometryProofs_HodgeCompCompareGeneric
import Theorems.hex_2b.hex_6f.Thm_P2M_GlobalTheory_augCot_properties__915c04dc6773
import Theorems.hex_c6.hex_74.Thm_P2M_UpperTheory_Reformulated_B_CardEmbeddingsRestrict_card_embeddings_restrict__3e5c16d106ca
import Theorems.hex_88.hex_6d.Thm_P2M_UpperTheory_Reformulated_B_DYla1_main__4c524b73bdcb

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OrVert
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.Ar GlobalTheory.CompanionTheory.Ar.OrVert

theorem P2M_GlobalTheory_CompanionTheory_Ar_OrVert_isSeparated_of_isProjOver__137439a57b4d {R : Type} [CommRing R] {X : Scheme.{0}} {f : X ⟶ Sp R} (h : IsProjOver f) :
    IsSeparated f := by sorry

alias «GlobalTheory».«CompanionTheory».«Ar».«OrVert».«isSeparated_of_isProjOver'» := P2M_GlobalTheory_CompanionTheory_Ar_OrVert_isSeparated_of_isProjOver__137439a57b4d
