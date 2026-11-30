-- Prove2me | Theorems.hex_56.hex_94.Thm_GlobalTheory_UnramTorsion_level_step
-- name    : GlobalTheory.UnramTorsion.level_step
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T12:19:48.605303+00:00
-- url     : https://prove2.me/theorems/56949504-a85b-4034-bc13-9d84b7ba5293
-- title:
--   Unram Torsion: level step
-- statement:
--   The Unram Torsion construction uses the level step property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PsiUnitOnOfFixedOverUnramifiedExtension.lean#L238-L322
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DegenerationProofs/PsiUnitOnOfFixedOverUnramifiedExtension.lean#L238-L322

import Mathlib
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_5e.hex_7d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_TwistBCPf
import Definitions.hex_ea.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_HeightTheory_RegVert
import Definitions.hex_63.hex_74.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_RelationsAreFunctions
import Definitions.hex_0e.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsPowEqOfBaseChange
import Definitions.hex_33.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsUniqueFactorOfIsAlgClosed
import Definitions.hex_93.hex_7e.Def_Development_AbelianVarietyTheory_Proofs_UnramifiedDepth_BiextensionSecondLawCommutativityValue
import Definitions.hex_57.hex_eb.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PsiUnitOnOfFixedOverUnramifiedExtension
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.UnramTorsion
open IsLocalRing GlobalTheory.TorusExt GlobalTheory.BXOf
variable {R : Type} [CommRing R] [IsDomain R] {D : DegPre R} {F : Type} [Field F] [Algebra (FractionRing R) F]
attribute [local instance] gtGroup

theorem GlobalTheory.UnramTorsion.level_step (hM : MulNSt) [IsNoetherianRing R] [IsAlgClosed F] [CharZero F] (hB : D.TauBimult) (hE : D.PsiEven)
    (P : PrimeSpectrum R) (J₀ : D.P.A.left → D.P.L.ι) (h₀ : ∀ x, x ∈ D.P.L.U (J₀ x)) (k : ℕ) (hk : k ≠ 0)
    (T : Subring F) [IsDiscreteValuationRing T] (φ : R →+* T)
    (hφ : ∀ r, (φ r : F) = algebraMap (FractionRing R) F (algebraMap R _ r))
    (hP : ∀ r, r ∈ P.asIdeal ↔ ¬ IsUnit (φ r)) (ϖ : T) (hϖ : Irreducible ϖ) (m : D.X → ℤ)
    (hm : ∀ χ, ∃ u : Tˣ, algebraMap (FractionRing R) F (psiLoc D χ (J₀ ((D.c χ).left P))) = ((u : T) : F) * (ϖ : F) ^ m χ)
    (hfix : ∀ σ : F ≃+* F, (∀ x ∈ T, σ x = x) → ∀ p q : QkPt D F k, QkExt σ.toRingHom p q → QkPt.Equiv D F p q) :
    (∀ y χ, (k : ℤ) ∣ m (y + χ) - m y - m χ) ∧ ∀ χ, m (-χ) = m χ := by sorry
