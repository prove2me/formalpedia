-- Prove2me | Theorems.hex_a9.hex_c4.Thm_GlobalTheory_TrueGeo_InducedSemiPos_smooth_psh_of_weight
-- name    : GlobalTheory.TrueGeo.InducedSemiPos.smooth_psh_of_weight
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T18:42:50.693754+00:00
-- url     : https://prove2.me/theorems/a9c4d669-7ebf-51f3-81cb-15dbac075efc
-- title:
--   Induced Semi Pos: smooth psh of weight
-- statement:
--   The Induced Semi Pos construction uses the smooth psh of weight property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MSmoothAndSemiPosIff.lean#L101-L126
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MSmoothAndSemiPosIff.lean#L101-L126

import Mathlib
import Definitions.hex_5d.hex_be.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RingKrullDimIntegers
import Definitions.hex_68.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntegralMulFderivOfTsupport
import Definitions.hex_86.hex_52.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GenericallySmoothModel
import Definitions.hex_5c.hex_df.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCoordsBaseChange
import Definitions.hex_41.hex_a3.Def_ReciprocityTheory_L2DbarEstimates_PlurisubharmonicCharts_AApproxC
import Definitions.hex_2a.hex_b9.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MSmoothAndSemiPosIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open CategoryTheory AlgebraicGeometry TopologicalSpace NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory GlobalTheory.Cartier GlobalTheory.ProjVar GlobalTheory.TrueGeo Formalism.BasicNotions
open Set Filter Topology GlobalTheory.CxPts GlobalTheory.CechPic GlobalTheory.ChartGlue
open GlobalTheory GlobalTheory.TrueGeo GlobalTheory.TrueGeo.InducedSemiPos
open Var
variable {F : Type} [Field F] {Y : Var F} {σ : F →+* ℂ} {Δ : Y.Dv} {m : Met Y σ Δ} {k : ℕ}

theorem GlobalTheory.TrueGeo.InducedSemiPos.smooth_psh_of_weight {L : LB Y.X} {r : L.ι → Y.Fnˣ} (hp : Presents Δ L r) {φ : Weight Y.str σ L}
    (hφ : φ.IsSmooth (Y.an σ)) (t : ℝ)
    (h : ∀ i, ∀ y ∈ ptsIn Y.str σ (L.U i), Real.exp (-t) * m.h (r i) y = Real.exp (-φ.φ i y)) :
    mSmooth Y σ Δ m ∧ (mPsh Y σ Δ m 0 ↔ φ.SemiPos (Y.an σ)) := by sorry
