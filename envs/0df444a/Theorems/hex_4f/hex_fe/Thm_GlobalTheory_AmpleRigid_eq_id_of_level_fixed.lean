-- Prove2me | Theorems.hex_4f.hex_fe.Thm_GlobalTheory_AmpleRigid_eq_id_of_level_fixed
-- name    : GlobalTheory.AmpleRigid.eq_id_of_level_fixed
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T05:02:49.441578+00:00
-- url     : https://prove2.me/theorems/4ffec98a-6e39-5a59-b6e3-6fcd64704244
-- title:
--   Ample Rigid: eq id of level fixed
-- statement:
--   The Ample Rigid construction uses the eq id of level fixed property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AmpleRigidLevelRigid.lean#L90-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AmpleRigidLevelRigid.lean#L90-L108

import Mathlib
import Definitions.hex_f2.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteOrderSt
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_b1.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_FixTorsionOfForallGeometric
import Definitions.hex_65.hex_99.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsWithoutCohomology
import Definitions.hex_30.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AmpleRigidLevelRigid
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt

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
open GlobalTheory GlobalTheory.AmpleRigid
open GlobalTheory.CechPic GlobalTheory.RealMult
variable {F : Type} [Field F] [NumberField F] {𝔠 : FracId F}

theorem GlobalTheory.AmpleRigid.eq_id_of_level_fixed (hS : SerreAmpleSt) {K : Type} [Field K] [IsAlgClosed K] (X : Obj F 𝔠 (Sp K))
    {N : ℕ} (hN : 3 ≤ N) (hNK : (N : K) ≠ 0) (β : X.Level N) (ψ : X.A.left ⟶ X.A.left)
    (hψ : X.IsPullBy X (𝟙 _) ψ) (hfix : ∀ i, (β.pt i).left ≫ ψ = (β.pt i).left) : ψ = 𝟙 _ := by sorry
