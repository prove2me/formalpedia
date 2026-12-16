-- Prove2me | Theorems.hex_77.hex_29.Thm_GlobalTheory_OrderElt_eq_of_associated_pow
-- name    : GlobalTheory.OrderElt.eq_of_associated_pow
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:33:22.008483+00:00
-- url     : https://prove2.me/theorems/77291471-6a59-5204-a034-3cddd47810df
-- title:
--   Order Elt: eq of associated pow
-- statement:
--   The Order Elt construction uses the eq of associated pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalBoundaryIdealGenerated.lean#L17-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalBoundaryIdealGenerated.lean#L17-L20

import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_36.hex_75.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsLevelFormAlongDvrStatement
import Definitions.hex_5c.hex_98.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_PolarizationTransferWithFunction
import Definitions.hex_5b.hex_35.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IdealAlongDvrArcs
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_bf.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SymmetricFormSumOfSquaresStatement
import Definitions.hex_b1.hex_1b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_BoundaryFormInLocalConeStatement
import Definitions.hex_85.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalBoundaryIdealGenerated
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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

theorem GlobalTheory.OrderElt.eq_of_associated_pow {W : Type} [CommRing W] [IsDomain W] {ϖ : W} (hϖ : Irreducible ϖ) {a b : ℕ}
    (h : Associated (ϖ ^ a) (ϖ ^ b)) : a = b := by sorry
