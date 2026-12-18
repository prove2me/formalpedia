-- Prove2me | Theorems.hex_cf.hex_03.Thm_UpperTheory_vertical_degree_rational_section
-- name    : UpperTheory.vertical_degree_rational_section
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T07:04:36.171619+00:00
-- url     : https://prove2.me/theorems/cf035a73-df46-5d13-a7f7-7fc5ffeda309
-- title:
--   Upper Theory: vertical degree rational section
-- statement:
--   The Upper Theory construction uses the vertical degree rational section property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/VerticalDegreeRationalSection.lean#L122-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/DivisorFrames/VerticalDegreeRationalSection.lean#L122-L161

import Mathlib
import Definitions.hex_1f.hex_bb.Def_Development_AutomorphicArithmetic_LocalEmbeddings_VertCmp
import Definitions.hex_d4.hex_95.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntersectionNumberEqGenericRankMulProjCurve
import Definitions.hex_a9.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SupportPushforwardSubsetImageOfIsClosedImmersion
import Definitions.hex_2e.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TopologicalKrullDimLeZeroOfSubset
import Definitions.hex_a7.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsSpecializesIsLocalization
import Definitions.hex_04.hex_bd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ClosedComplementDimBound
import Definitions.hex_85.hex_a8.Def_Development_AutomorphicArithmetic_DivisorFrames_LengthStalkPushforwardClosed
import Definitions.hex_d3.hex_dd.Def_Development_AutomorphicArithmetic_DivisorFrames_IntersectionLengthPushforward
import Definitions.hex_6b.hex_8d.Def_Development_AutomorphicArithmetic_DivisorFrames_VerticalDegreeRationalSection
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry IsLocalRing NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Pj
open GlobalTheory GlobalTheory.Cartier GlobalTheory.CechPic GlobalTheory.ProjVar GlobalTheory.TrueGeo GlobalTheory.Vert GlobalTheory.ShFam GlobalTheory.ShFam.Pad GlobalTheory.LocM GlobalTheory.Toroidal
open GlobalTheory.VertCmp
open scoped Classical

theorem UpperTheory.vertical_degree_rational_section :
    ∀ (O : Type) [CommRing O] [IsDomain O] [IsDiscreteValuationRing O] (p : ℕ) [Fact p.Prime] [CharZero O] [CharP (ResidueField O) p] [Finite (ResidueField O)] (B : Vert.Model O), GlobalTheory.IsNormalScheme B.X → ∀ (d : ℕ), B.relDim = d → ∀ (P : VertDiv B) (s : P.M.ι → B.X.functionFieldˣ) (hs : IsRatSec P.M s), IsSecOf P s → ∀ (L : Fin d → LB B.X) (hL : ∀ k, (L k).IsLB), B.vDeg P.cls (∏ k, Vert.c1 (L k) (hL k)) * (resDeg O p : ℚ) = ((∑ᶠ ζ, (divOfRatSec P.isLB hs).mult ζ * pdeg p L ζ : ℤ) : ℚ) := by sorry
