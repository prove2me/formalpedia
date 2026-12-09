-- Prove2me | Theorems.hex_4c.hex_ef.Thm_GlobalTheory_DeRham_exists_const
-- name    : GlobalTheory.DeRham.exists_const
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-09T17:44:38.119594+00:00
-- url     : https://prove2.me/theorems/4cefe962-358b-57d1-9b39-da6547861693
-- title:
--   De Rham: exists const
-- statement:
--   The De Rham construction uses the exists const property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GroupLiftTangentCompatibility.lean#L94-L111
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/GroupLiftTangentCompatibility.lean#L94-L111

import Mathlib
import Definitions.hex_de.hex_be.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ExistsUniqueIsTanFrameOfIsEmpty
import Definitions.hex_3f.hex_19.Def_Development_AbelianVarietyTheory_Definitions_Divisors_P22
import Definitions.hex_0d.hex_28.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__GrothendieckDeformation_ff6b09ea23de3379
import Definitions.hex_92.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerMatrixUnique
import Definitions.hex_13.hex_8b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GroupLiftTangentCompatibility
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap
import Theorems.hex_c6.hex_8f.Thm_GlobalTheory_ArcConst_exists_const
import Theorems.hex_d9.hex_67.Thm_GlobalTheory_FamIntAt_exists_const
import Theorems.hex_64.hex_ec.Thm_GlobalTheory_QkPairing_exists_const
import Theorems.hex_18.hex_e2.Thm_GlobalTheory_QuotCoord_exists_const
import Theorems.hex_24.hex_05.Thm_GlobalTheory_RigidLinearisation_exists_const
import Theorems.hex_7d.hex_c3.Thm_GlobalTheory_SS_OrdTwist_exists_const
import Theorems.hex_c5.hex_bc.Thm_GlobalTheory_SymLiftOdd_exists_const
import Theorems.hex_ae.hex_55.Thm_GlobalTheory_WeightGen_exists_const
import Theorems.hex_fd.hex_72.Thm_ReciprocityTheory_ChartRestriction_G_H1_exists_const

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
open NumberField ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj
open AlgebraicGeometry CategoryTheory MonObj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.DeRham
open GlobalTheory.Cris GlobalTheory.Published GlobalTheory.Published.AbelianDeRham TensorProduct
variable {R : Type} [CommRing R] {A : Over (Sp R)} [GrpObj A]

theorem GlobalTheory.DeRham.exists_const (A : Over (Sp R)) [GrpObj A] :
    ∃ (C : Over (Sp (DualNumber R))) (_ : GrpObj C) (φ : C.left ⟶ A.left) (j : A.left ⟶ C.left),
      IsGrpPullback C A (spMap (algebraMap R (DualNumber R))) φ ∧ IsGrpPullback A C (epsRed R) j ∧
        j ≫ φ = 𝟙 _ := by sorry
