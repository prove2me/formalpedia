-- Prove2me | Theorems.hex_bc.hex_df.Thm_GlobalTheory_ShFam_Pad_GenId_exists_special
-- name    : GlobalTheory.ShFam.Pad.GenId.exists_special
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T01:52:29.998835+00:00
-- url     : https://prove2.me/theorems/bcdf75da-6127-5926-9f03-c923a4f9dd2b
-- title:
--   Gen Id: exists special
-- statement:
--   The Gen Id construction uses the exists special property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsChartOfMaximal.lean#L115-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/ExistsChartOfMaximal.lean#L115-L122

import Mathlib
import Definitions.hex_3d.hex_84.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ChiLenPicPushforwardOfIsClosedImmersion
import Definitions.hex_55.hex_3e.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsClosedImmersionBaseChange
import Definitions.hex_d5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ScaleZeroComp
import Definitions.hex_7b.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsLogGrNormSubLe
import Definitions.hex_b1.hex_af.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsUnitSectionOfLocalValues
import Definitions.hex_c1.hex_5a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsScfEmbeddingDvd
import Definitions.hex_7d.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPointOfIntegralPoint
import Definitions.hex_b8.hex_a7.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DividesOfNormBoundedPoints
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_f4.hex_66.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExistsChartOfMaximal
import Theorems.hex_3a.hex_ad.Thm_GlobalTheory_TorusUnit_IsCharNear_residueField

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
open AlgebraicGeometry CategoryTheory Limits NumberField TopologicalSpace IsLocalRing
open ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj GlobalTheory.LocM
open Formalism.MainNotions.DIV.Cons (intO SCF)
open GlobalTheory.FieldPtGlue GlobalTheory.ShFam.Pad.Pull
open GlobalTheory GlobalTheory.ShFam GlobalTheory.ShFam.Pad
open GlobalTheory.ShFam.Pad.GenId
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E} {Dw : Datum H}
  {Xo : ∀ l : Level H, Moduli Dw l} {p : ℕ} {W : ValuationSubring ℂ} {Y : LocalSystem Xo p W} {i₀ : Idx H p}
  (hp : p.Prime) (hW : (p : ℂ) ∈ W.nonunits) {Z : LocM.Mdl Y i₀}
include hp hW

theorem GlobalTheory.ShFam.Pad.GenId.exists_special (z : Z.X) : ∃ x : Z.X, z ⤳ x ∧ (p : Z.X.residueField x) = 0 := by sorry
