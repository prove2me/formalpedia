-- Prove2me | Theorems.hex_86.hex_0a.Thm_UpperTheory_Gal_Ord_tan
-- name    : UpperTheory.Gal.Ord.tan
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-17T23:22:44.815488+00:00
-- url     : https://prove2.me/theorems/860a695b-2d56-56e3-bb41-e56319428037
-- title:
--   Ord: tan
-- statement:
--   The Ord construction uses the tan property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RadicalStalks/OneLeft.lean#L48-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/RadicalStalks/OneLeft.lean#L48-L128

import Definitions.hex_ae.hex_22.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_IsConst
import Definitions.hex_42.hex_c5.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__CrystallinePull2SumCup_58eb8b9f79a66057
import Definitions.hex_c4.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullbackFormVanishesTangentsOfLieBasis
import Definitions.hex_05.hex_98.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeFirstDeRhamStructure
import Definitions.hex_e1.hex_71.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AbelianSchemeFieldSmoothOfRelativeDimensionExist
import Definitions.hex_a8.hex_c7.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_RadicalStalks_OneLeft
import Theorems.hex_e6.hex_00.Thm_GlobalTheory_ZJ_Core_Test_cl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Cris GlobalTheory.DeRham GlobalTheory.ConjSeq GlobalTheory.UPel.HT GlobalTheory.UPel.HT.ES UpperTheory.Gal.Ord
open scoped TensorProduct

theorem UpperTheory.Gal.Ord.tan :
    ∀ (k : Type) [Field k] (A : Over (Sp k)) [GrpObj A], IsAbelianScheme A →
      ∀ (σ : k →+* k) (ψ : A.left ⟶ A.left) (hψ : SMor A σ ψ), Function.Surjective σ →
      ∀ v : epsR k ⟶ A, IsTangent v →
        ((∀ f : Form (A.hom ≫ 𝟙 _), Form.cl _ f ∈ primDR A → tanVal v (hψ.isMor.pullForm f) = 0) ↔
          IsConst (v.left ≫ ψ)) := by sorry
