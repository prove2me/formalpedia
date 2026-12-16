-- Prove2me | Theorems.hex_c5.hex_d7.Thm_GlobalTheory_OrderElt_diag_eq
-- name    : GlobalTheory.OrderElt.diag_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T09:31:31.75266+00:00
-- url     : https://prove2.me/theorems/c5d7a872-8cb5-5628-ad53-58adcd5a6a5e
-- title:
--   Order Elt: diag eq
-- statement:
--   The Order Elt construction uses the diag eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalBoundaryIdealGenerated.lean#L35-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/LocalBoundaryIdealGenerated.lean#L35-L39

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
import Theorems.hex_ca.hex_f6.Thm_GlobalTheory_ThetaInvPart_diag_eq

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

theorem GlobalTheory.OrderElt.diag_eq {R : Type} [CommRing R] [IsDomain R] {Dg : DegPre R} {W : Type} [CommRing W] {f : R →+* W} {ϖ : W}
    {be : LinearMap.BilinForm ℤ Dg.X} (hF : FormAt Dg f ϖ be) (y : Dg.X) :
    be y y = 2 * ((be y y / 2).toNat : ℤ) := by sorry
