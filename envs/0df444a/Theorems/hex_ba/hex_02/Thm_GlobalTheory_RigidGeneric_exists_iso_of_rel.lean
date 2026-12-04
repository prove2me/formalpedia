-- Prove2me | Theorems.hex_ba.hex_02.Thm_GlobalTheory_RigidGeneric_exists_iso_of_rel
-- name    : GlobalTheory.RigidGeneric.exists_iso_of_rel
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T09:14:56.812951+00:00
-- url     : https://prove2.me/theorems/ba020450-1621-554c-b9c5-60fa817429ab
-- title:
--   Rigid Generic: exists iso of rel
-- statement:
--   The Rigid Generic construction uses the exists iso of rel property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsGenericFibreIsoOfCompatibleThickenings.lean#L306-L375
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/ExistsGenericFibreIsoOfCompatibleThickenings.lean#L306-L375

import Mathlib
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_9b.hex_69.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AgreeOfCore
import Definitions.hex_0e.hex_77.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_DataRigidTorsionOfDataRigid
import Definitions.hex_1f.hex_75.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_PhiGenPf
import Definitions.hex_60.hex_17.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecEqZeroAndHomEqOfThickenings
import Definitions.hex_67.hex_be.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_IntegralSectionsCorrespond
import Definitions.hex_8b.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_PolAVNonzeroLocusCoverAffine
import Definitions.hex_5a.hex_67.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsGenericFibreIsoOfCompatibleThickenings
import Theorems.hex_ef.hex_e9.Thm_GlobalTheory_AmpleSpan_EmbedsBy_pull
import Theorems.hex_e3.hex_90.Thm_GlobalTheory_SecRingIso_IsQuot_pull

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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RigidGeneric
open GlobalTheory.SecRingIso ReciprocityTheory.ChartRestriction.G.DVR

theorem GlobalTheory.RigidGeneric.exists_iso_of_rel (hL : Laws) {R : Type} [CommRing R] [IsDomain R] {X X' : Scheme.{0}} (p : X ⟶ Sp R)
    (p' : X' ⟶ Sp R) {L : LB X} {L' : LB X'} (l : L.IsLB) (l' : L'.IsLB) (A A' : PolAV (Sp (FractionRing R)))
    {ψ : A.A.left ⟶ X} {ψ' : A'.A.left ⟶ X'} (hψ : ψ ≫ p = A.A.hom ≫ spMap (algebraMap R _))
    (hψ' : ψ' ≫ p' = A'.A.hom ≫ spMap (algebraMap R _)) (inj : ∀ W, Function.Injective (ψ.app W).hom)
    (inj' : ∀ W, Function.Injective (ψ'.app W).hom) {v : LB.Iso A.L (L.pull ψ)} {v' : LB.Iso A'.L (L'.pull ψ')}
    (hv : PGen v) (hv' : PGen v')
    (lf : ∀ k, 1 ≤ k → ∀ a : H0 A.L k, ∃ c : R, c ≠ 0 ∧ ∃ (σ : H0 L k) (b : H0 A.L k), Pulls v σ b ∧
      fn b = consts A.L A.A.hom (algebraMap R _ c) * fn a)
    (lf' : ∀ k, 1 ≤ k → ∀ a : H0 A'.L k, ∃ c : R, c ≠ 0 ∧ ∃ (σ : H0 L' k) (b : H0 A'.L k), Pulls v' σ b ∧
      fn b = consts A'.L A'.A.hom (algebraMap R _ c) * fn a)
    (Ag : ∀ k, H0 L' k → H0 L k → Prop)
    (hc : ∀ k (c : R) s' s t' t d' d, Ag k s' s → Ag k t' t → fn d' = fn s' + consts L' p' c * fn t' →
      fn d = fn s + consts L p c * fn t → Ag k d' d)
    (hm : ∀ n m s' s t' t d' d, Ag n s' s → Ag m t' t → fn d' = fn s' * fn t' → fn d = fn s * fn t → Ag (n + m) d' d)
    (hz : ∀ k s' s, Ag k s' s → (fn s' = 0 ↔ fn s = 0))
    (he : ∀ k, 1 ≤ k → ∀ s : H0 L k, ∃ c : R, c ≠ 0 ∧ ∃ t' t, Ag k t' t ∧ fn t = consts L p c * fn s)
    (he' : ∀ k, 1 ≤ k → ∀ s' : H0 L' k, ∃ c : R, c ≠ 0 ∧ ∃ t' t, Ag k t' t ∧ fn t' = consts L' p' c * fn s') :
    ∃ (Φ : A'.A ≅ A.A) (w : LB.Iso A'.L (A.L.pull Φ.hom.left)), PGen w ∧ ∀ k, 1 ≤ k → ∀ σ' σ a' a, Ag k σ' σ →
      Pulls v' σ' a' → Pulls v σ a → Pulls w a a' := by sorry
