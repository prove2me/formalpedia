-- Prove2me | Theorems.hex_9b.hex_cc.Thm_GlobalTheory_T_exists_symmetric_form_along_dvr
-- name    : GlobalTheory.T.exists_symmetric_form_along_dvr
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T13:44:03.452426+00:00
-- url     : https://prove2.me/theorems/9bcc4a6c-e21a-5338-b374-f6e0fee7402c
-- title:
--   T: exists symmetric form along dvr
-- statement:
--   The T construction uses the exists symmetric form along dvr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSymmetricFormAlongDvrStatement.lean#L10-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsSymmetricFormAlongDvrStatement.lean#L10-L14

import Mathlib
import Definitions.hex_fe.hex_01.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSymmetricFormAlongDvr
import Mathlib
import Definitions.hex_8d.hex_38.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_BlowPolSt
import Definitions.hex_16.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_PsiCoordExistsUniqueUpToUnitLocal
import Definitions.hex_cd.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsSymmetricFormAlongDvrStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.Toroidal GlobalTheory.Models GlobalTheory.LN GlobalTheory.ShFam GlobalTheory.PolFan GlobalTheory.TorRef
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_symmetric_form_along_dvr : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R] [CharZero R], IsIntegrallyClosed R →
    ∀ (Dg : DegData R (maximalIdeal R)) (W : Type) [CommRing W] [IsDomain W] [IsDiscreteValuationRing W] (f : R →+* W),
    Function.Injective f → ∀ ϖ : W, Irreducible ϖ →
    ∃ be : LinearMap.BilinForm ℤ Dg.toPre.X, (∀ y z, be y z = be z y) ∧ FormAt Dg.toPre f ϖ be := by sorry
