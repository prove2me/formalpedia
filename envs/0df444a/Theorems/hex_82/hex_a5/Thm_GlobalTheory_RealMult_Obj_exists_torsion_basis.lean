-- Prove2me | Theorems.hex_82.hex_a5.Thm_GlobalTheory_RealMult_Obj_exists_torsion_basis
-- name    : GlobalTheory.RealMult.Obj.exists_torsion_basis
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T10:50:13.046554+00:00
-- url     : https://prove2.me/theorems/82a5094a-84fb-51f9-a2bb-389ad649e04a
-- title:
--   Obj: exists torsion basis
-- statement:
--   The Obj construction uses the exists torsion basis property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyLevelStructureComplex.lean#L32-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/NonemptyLevelStructureComplex.lean#L32-L38

import Mathlib
import Definitions.hex_be.hex_e2.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HilbertKodairaSpencer_8676c4eff2219fde
import Definitions.hex_3f.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsUniqueDetGen
import Definitions.hex_3f.hex_e8.Def_Development_AbelianVarietyTheory_Proofs_DegenerationProofs_PolarisedAVIsoDescendsOfRationalThreeTorsion
import Definitions.hex_4b.hex_60.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRealMultiplicationUniformizationStatement
import Definitions.hex_5d.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTorsionBasisRealMultiplicationStatement
import Definitions.hex_bc.hex_d0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TorsionPointDefinedOverBaseStatement
import Definitions.hex_37.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_NonemptyLevelStructureComplex
import Theorems.hex_03.hex_1a.Thm_Formalism_BaseCaseIdentities_OrdGE_X
import Theorems.hex_8d.hex_46.Thm_GlobalTheory_FormalLog_CZ_pt
import Theorems.hex_04.hex_4f.Thm_GlobalTheory_ThetaFn_HasAnConst_act
import Theorems.hex_46.hex_e0.Thm_GlobalTheory_TorsionPoints_exists_torsion_basis
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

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
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.Semi GlobalTheory.RealMult
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.RealMult GlobalTheory.RealMult.Obj

theorem GlobalTheory.RealMult.Obj.exists_torsion_basis (F : Type) [Field F] [NumberField F] (𝔠 : FracId F) (X : Obj F 𝔠 (Sp ℂ)) (N : ℕ)
    (hN : 1 ≤ N) :
    ∃ pt : Fin 2 → (𝟙_ (Over (Sp ℂ)) ⟶ X.A), (∀ i, pt i ^ N = 1) ∧
      (∀ a b : 𝓞 F, (pt 0 ≫ X.rm.act a) * (pt 1 ≫ X.rm.act b) = 1 → (N : 𝓞 F) ∣ a ∧ (N : 𝓞 F) ∣ b) ∧
      ∀ y : 𝟙_ (Over (Sp ℂ)) ⟶ X.A, y ^ N = 1 → ∃ a b : 𝓞 F, y = (pt 0 ≫ X.rm.act a) * (pt 1 ≫ X.rm.act b) := by sorry
