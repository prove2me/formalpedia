-- Prove2me | Theorems.hex_b3.hex_06.Thm_GlobalTheory_CompleteClosedDvr_exists_complete_dvr_isAlgClosed
-- name    : GlobalTheory.CompleteClosedDvr.exists_complete_dvr_isAlgClosed
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-18T01:01:32.218481+00:00
-- url     : https://prove2.me/theorems/b306ae7d-91cb-5244-9a75-1ddbfbef306a
-- title:
--   Complete Closed Dvr: exists complete dvr is Alg Closed
-- statement:
--   The Complete Closed Dvr construction uses the exists complete dvr is Alg Closed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompleteDvrAlgClosedResidueInjectiveLocal.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompleteDvrAlgClosedResidueInjectiveLocal.lean#L13-L23

import Mathlib
import Definitions.hex_5a.hex_3f.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HasRigidCoords
import Definitions.hex_87.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsProperRestrictOfPsiUnitOn
import Definitions.hex_21.hex_23.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_RangeAlgebraMapEqIInfDiscreteValuationSubring
import Definitions.hex_02.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompleteDvrAlgClosedResidueInjectiveLocal
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj IsLocalRing NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.AnForm.R
open GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.PolFan GlobalTheory.UChart GlobalTheory.UCanon
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.CompleteClosedDvr

theorem GlobalTheory.CompleteClosedDvr.exists_complete_dvr_isAlgClosed : ∀ (V : Type) [CommRing V] [IsDomain V] [IsLocalRing V] [IsNoetherianRing V], ¬ IsField V → Nonempty (ℚ →+* V) → ∃ (W : Type) (_ : CommRing W) (_ : IsDomain W) (_ : IsDiscreteValuationRing W) (ρ : V →+* W), IsAdicComplete (maximalIdeal W) W ∧ IsAlgClosed (ResidueField W) ∧ Function.Injective ρ ∧ IsLocalHom ρ := by sorry
