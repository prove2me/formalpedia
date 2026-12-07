-- Prove2me | Theorems.hex_b7.hex_b5.Thm_GlobalTheory_TrueGeo_InducedSemiPos_mSmooth_and_semiPos_iff
-- name    : GlobalTheory.TrueGeo.InducedSemiPos.mSmooth_and_semiPos_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-07T18:42:23.505683+00:00
-- url     : https://prove2.me/theorems/b7b58a45-52fa-5926-b587-d9d3c48b45d4
-- title:
--   Induced Semi Pos: m Smooth and semi Pos iff
-- statement:
--   The Induced Semi Pos construction uses the m Smooth and semi Pos iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MSmoothAndSemiPosIff.lean#L130-L158
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MSmoothAndSemiPosIff.lean#L130-L158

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

theorem GlobalTheory.TrueGeo.InducedSemiPos.mSmooth_and_semiPos_iff : ∀ (F : Type) [Field F] [NumberField F] (C : CxSt F) (Y : Var F) (A : Adl C Y) (M : TrueGeo.Model Y) (L : HermLB M.p) (k : ℕ+) (cf : HeightOneSpectrum (𝓞 F) → ℝ), A.Induced M L k cf → (∀ σ, C.mSmooth Y σ A.D (A.m σ)) ∧ (A.SemiPos ↔ L.SemiPos Y.dim) := by sorry
