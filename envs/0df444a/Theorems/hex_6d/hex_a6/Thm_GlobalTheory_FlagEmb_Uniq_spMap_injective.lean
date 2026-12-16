-- Prove2me | Theorems.hex_6d.hex_a6.Thm_GlobalTheory_FlagEmb_Uniq_spMap_injective
-- name    : GlobalTheory.FlagEmb.Uniq.spMap_injective
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T20:55:07.542293+00:00
-- url     : https://prove2.me/theorems/6da610e0-c857-5d3a-87ff-6db96bcb813e
-- title:
--   Uniq: sp Map injective
-- statement:
--   The Uniq construction uses the sp Map injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PreModelChartTransition.lean#L21-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/PreModelChartTransition.lean#L21-L22

import Mathlib
import Definitions.hex_df.hex_62.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsFrameCover
import Definitions.hex_e2.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PluckerVectorBlockTriangularFrameChange
import Definitions.hex_84.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DiagNeZeroOfTriangularIndependentStatement
import Definitions.hex_c6.hex_df.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartGluingStatement
import Definitions.hex_24.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_FramesAgreeOnLieEmbeddingChartStatement
import Definitions.hex_5d.hex_a5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PreModelChartTransition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM GlobalTheory.ShFam.Pad GlobalTheory.ProjSpace GlobalTheory.FlagEmb
open Formalism.MainNotions.DIV.Cons (intO)
open GlobalTheory GlobalTheory.FlagEmb GlobalTheory.FlagEmb.Uniq

theorem GlobalTheory.FlagEmb.Uniq.spMap_injective {A B : Type} [CommRing A] [CommRing B] {f g : A →+* B} (h : spMap f = spMap g) : f = g := by sorry
