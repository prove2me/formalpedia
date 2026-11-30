-- Prove2me | Theorems.hex_c4.hex_f7.Thm_GlobalTheory_UU_ExpExt_comb_surj
-- name    : GlobalTheory.UU.ExpExt.comb_surj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-27T09:17:37.249799+00:00
-- url     : https://prove2.me/theorems/c4f7ebc0-2175-5a57-875e-263f012faf9e
-- title:
--   Exp Ext: comb surj
-- statement:
--   The Exp Ext construction uses the comb surj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/CombBijective.lean#L88-L112
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/UniformizationProofs/CombBijective.lean#L88-L112

import Mathlib
import Definitions.hex_6e.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_CubeVal
import Definitions.hex_ba.hex_ca.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_UnifUniqSt
import Definitions.hex_81.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_IsNsmul
import Definitions.hex_96.hex_31.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_QkToAkU
import Definitions.hex_99.hex_d7.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_ExistsUniqueSamePt
import Definitions.hex_b9.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_CoherentCohomologyProofs_IsAffineHomOfIsPullbackSpecMap
import Definitions.hex_e6.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsPullSecSval
import Definitions.hex_1f.hex_75.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_SvalSecComb
import Definitions.hex_12.hex_f8.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExpFOfExpT
import Definitions.hex_5b.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ExistsExpansionSectionLineBundlePowerStatement
import Definitions.hex_f1.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_CombBijective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.UU
noncomputable section
open GlobalTheory GlobalTheory.UU GlobalTheory.UU.ExpExt
open GlobalTheory.QCoh.Qcqs TopologicalSpace
variable {V W : Type} [CommRing V] [CommRing W] [Algebra V W] {n : ℕ} (b : Module.Basis (Fin n) V W)
  {X Y : Scheme.{0}} {p : X ⟶ Spec (.of V)} {q : Y ⟶ Spec (.of W)} {π : Y ⟶ X}
variable (H : IsPullback π q p (Spec.map (CommRingCat.ofHom (algebraMap V W))))
include H

theorem GlobalTheory.UU.ExpExt.comb_surj {U : X.Opens} (s : Γ(Y, π ⁻¹ᵁ U)) : ∃ a : Fin n → Γ(X, U),
    ∀ (Z : Scheme.{0}) (r : Z ⟶ Y) (z : Z), r z ∈ π ⁻¹ᵁ U →
      gs r z _ s = ∑ i, gs (r ≫ q) z ⊤ (cst (b i)) * gs (r ≫ π) z U (a i) := by sorry
