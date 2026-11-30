-- Prove2me | Theorems.hex_ce.hex_bb.Thm_GlobalTheory_AmpPull_lin_pt_iff
-- name    : GlobalTheory.AmpPull.lin_pt_iff
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:13:27.06005+00:00
-- url     : https://prove2.me/theorems/cebb781c-b67e-5c54-85df-3f4d39cbe923
-- title:
--   Amp Pull: lin pt iff
-- statement:
--   The Amp Pull construction uses the lin pt iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/AmpleDeterminantFramesPullbackOfIsAffineHom.lean#L141-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/AmpleDeterminantFramesPullbackOfIsAffineHom.lean#L141-L152

import Mathlib
import Definitions.hex_11.hex_5f.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_UniformisationConclusion
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_66.hex_5a.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_RigidSys
import Definitions.hex_6a.hex_f4.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_Splits
import Definitions.hex_42.hex_3e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GtBaseChangeSt
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_27.hex_b3.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_TopAmpExists
import Definitions.hex_5e.hex_b6.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ArcFamSt
import Definitions.hex_f7.hex_a5.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_HomExtSt
import Definitions.hex_f5.hex_19.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_FiniteHomogeneousInf
import Definitions.hex_9c.hex_d5.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_ImmersedBy
import Definitions.hex_1a.hex_96.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_UTorsSt
import Definitions.hex_fa.hex_3f.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_SemistableReduction__SemistableReductionSt_184d2c70c106979e
import Definitions.hex_d6.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_AdmissiblePadicIntMaximalIdeal
import Definitions.hex_88.hex_15.Def_Development_AbelianVarietyTheory_Definitions_ThetaMetrics_MemNonzeroLocusIffPowFn
import Definitions.hex_c2.hex_64.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsUniqueSecPull
import Definitions.hex_7c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ExistsIsFibreIso
import Definitions.hex_3b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AmpleDeterminantFramesPullbackOfIsAffineHom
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
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.AmpPull
open GlobalTheory.LN GlobalTheory.ArcPull
variable {Z Z' : Scheme.{0}} {G : Over Z} {G' : Over Z'} {L : LB G.left} {L' : LB G'.left} {f : Z' ⟶ Z}
  {φ : G'.left ⟶ G.left}
variable {w : LB.Iso L' (L.pull φ)}

theorem GlobalTheory.AmpPull.lin_pt_iff {N n : ℕ} {T₁' T₂' : Over Z'} {T₁ T₂ : Over Z} {κ₁ : (T₁' ⊗ G').left ⟶ (T₁ ⊗ G).left}
    {κ₂ : (T₂' ⊗ G').left ⟶ (T₂ ⊗ G).left} {h' : T₁' ⟶ T₂'} {h : T₁ ⟶ T₂}
    (hs : (h' ▷ G').left ≫ κ₂ = κ₁ ≫ (h ▷ G).left) {s : LB.Sec (LPow G L (N : ℤ) T₁)} {s'} (R : Rel w κ₁ s s')
    {b : Fin n → LB.Sec (LPow G L (N : ℤ) T₂)} {b' : Fin n → LB.Sec (LPow G' L' (N : ℤ) T₂')}
    (Rb : ∀ i, Rel w κ₂ (b i) (b' i)) {Y : Scheme.{0}} (r : Y ⟶ (T₁' ⊗ G').left) (y : Y) {J J'} (hJ : Good L y J) (hJ' : Good L' y J')
    (c : Fin n → Y.presheaf.stalk y) :
    (sv s (r ≫ κ₁) y J = ∑ i, c i * sv (b i) ((r ≫ κ₁) ≫ (h ▷ G).left) y J) ↔
      sv s' r y J' = ∑ i, c i * sv (b' i) (r ≫ (h' ▷ G').left) y J' := by sorry
