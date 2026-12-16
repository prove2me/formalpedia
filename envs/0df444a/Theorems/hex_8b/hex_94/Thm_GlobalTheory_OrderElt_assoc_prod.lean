-- Prove2me | Theorems.hex_8b.hex_94.Thm_GlobalTheory_OrderElt_assoc_prod
-- name    : GlobalTheory.OrderElt.assoc_prod
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:38:41.522029+00:00
-- url     : https://prove2.me/theorems/8b941852-7969-5f95-bc92-fc2d7791e197
-- title:
--   Order Elt: assoc prod
-- statement:
--   The Order Elt construction uses the assoc prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalBoundaryIdealGenerated.lean#L22-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalBoundaryIdealGenerated.lean#L22-L33

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_36.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelFormAlongDvrStatement
import Definitions.hex_5c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferWithFunction
import Definitions.hex_5b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdealAlongDvrArcs
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_bf.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricFormSumOfSquaresStatement
import Definitions.hex_b1.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryFormInLocalConeStatement
import Definitions.hex_85.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalBoundaryIdealGenerated
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing TopologicalSpace
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R Formalism.L2.Pj
open GlobalTheory GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.TorRef
open GlobalTheory GlobalTheory.OrderElt

theorem GlobalTheory.OrderElt.assoc_prod {R : Type} [CommRing R] [IsDomain R] (Dg : DegPre R) {W : Type} [CommRing W] (f : R →+* W) (ϖ : W)
    (be : LinearMap.BilinForm ℤ Dg.X) (hF : FormAt Dg f ϖ be) {m : ℕ} (y : Fin m → Dg.X) (r : Fin m → R)
    (hr : ∀ i, PsiCoord Dg (y i) (r i)) (c : Fin m → ℕ) :
    Associated (f (∏ i, r i ^ c i)) (ϖ ^ ∑ i, c i * (be (y i) (y i) / 2).toNat) := by sorry
