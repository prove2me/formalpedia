-- Prove2me | Theorems.hex_4c.hex_aa.Thm_GlobalTheory_RealMult_Obj_exists_lieEquiv
-- name    : GlobalTheory.RealMult.Obj.exists_lieEquiv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T04:29:31.002696+00:00
-- url     : https://prove2.me/theorems/4caa88ce-9518-5b7f-bee3-f0d1bad6a376
-- title:
--   Obj: exists lie Equiv
-- statement:
--   The Obj construction uses the exists lie Equiv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueDetGen.lean#L95-L101
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsUniqueDetGen.lean#L95-L101

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_b9.hex_ff.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_ExistsPullbackDegPreStrictLineBundleIso
import Definitions.hex_27.hex_e7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingActionOfIsGrpPullback
import Definitions.hex_37.hex_fc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSquareDiagonalSectionsGeneratedStatement
import Definitions.hex_30.hex_0e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSquareActionBundleIsoStatement
import Definitions.hex_0d.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSquareDiagonalRelAmpleStatement
import Definitions.hex_92.hex_36.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackSquareActionSectionsGeneratedStatement
import Definitions.hex_c1.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullByCompStatement
import Definitions.hex_8d.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsPullByFactorThroughStatement
import Definitions.hex_de.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LevelStructurePullbackExistsStatement
import Definitions.hex_81.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieAlgebraFiniteProjectiveRankStatement
import Definitions.hex_9a.hex_1e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LieAlgebraBaseChangeIsoStatement
import Definitions.hex_85.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueBaseChangeVolumeFormStatement
import Definitions.hex_e9.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TopExteriorDualInvertibleStatement
import Definitions.hex_e9.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BaseChangeModuleTensorActionStatement
import Definitions.hex_4c.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ModuleActionOfFieldFibresStatement
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory
  CartesianMonoidalCategory MonObj TensorProduct NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RealMult GlobalTheory.RealMult.Obj
open GlobalTheory.CechPic
variable {F : Type} [Field F] [NumberField F] {𝔠 : FracId F}
variable {R R' : Type} [CommRing R] [CommRing R']

theorem GlobalTheory.RealMult.Obj.exists_lieEquiv [Algebra R R'] {X : Obj F 𝔠 (Sp R)} {X' : Obj F 𝔠 (Sp R')}
    {φ : X'.A.left ⟶ X.A.left} (h : X'.IsPullBy X (spMap (algebraMap R R')) φ) :
    ∃ e : R' ⊗[R] X.Lie ≃ₗ[R'] X'.Lie, (∀ v v', LieCorr (algebraMap R R') φ v v' ↔ v' = e (1 ⊗ₜ v)) ∧
      ∀ (a : 𝓞 F) (v : X.Lie), e (1 ⊗ₜ (a • v)) = a • e (1 ⊗ₜ v) := by sorry
