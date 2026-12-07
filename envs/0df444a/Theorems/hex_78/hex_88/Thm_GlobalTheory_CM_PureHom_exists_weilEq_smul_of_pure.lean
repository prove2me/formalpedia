-- Prove2me | Theorems.hex_78.hex_88.Thm_GlobalTheory_CM_PureHom_exists_weilEq_smul_of_pure
-- name    : GlobalTheory.CM.PureHom.exists_weilEq_smul_of_pure
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T11:02:25.409654+00:00
-- url     : https://prove2.me/theorems/7888e900-d9d8-5024-b7b0-61720c400757
-- title:
--   Pure Hom: exists weil Eq smul of pure
-- statement:
--   The Pure Hom construction uses the exists weil Eq smul of pure property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWeilPairingEqCmIntegerOfPureType.lean#L38-L110
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsWeilPairingEqCmIntegerOfPureType.lean#L38-L110

import Mathlib
import Definitions.hex_41.hex_3d.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PointShiftSt
import Definitions.hex_fd.hex_ca.Def_Development_AbelianVarietyTheory_Definitions_Divisors_HtValOnSubset
import Definitions.hex_cd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsHomFamilyOfPureTypeComplexTriple
import Definitions.hex_0f.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_ThetaUniformisationComplexAbelianVariety
import Definitions.hex_22.hex_cc.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_AbelianSchemeLawsUnconditional
import Definitions.hex_46.hex_bf.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsSmulOfRankOneStatement
import Definitions.hex_ce.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsLinearEndomorphismOfConjugateAdjointFormStatement
import Definitions.hex_1e.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsWeilPairingEqCmIntegerOfPureType
import Theorems.hex_92.hex_44.Thm_GlobalTheory_CompHt_PointOver_act

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory GlobalTheory GlobalTheory.CM GlobalTheory.FlatCM
open scoped CategoryTheory.Obj
noncomputable section
open GlobalTheory GlobalTheory.CM GlobalTheory.CM.PureHom
open PureTriple

theorem GlobalTheory.CM.PureHom.exists_weilEq_smul_of_pure : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (A B : PAT H (Sp ℂ)) (p q : ℕ), p + q = 1 → (∀ τ : 𝓞 E →+* ℂ, (τ H.rt = H.rt0 → LieMult A.t.act (𝟙 (Sp ℂ)) τ p) ∧ (τ H.rt ≠ H.rt0 → LieMult A.t.act (𝟙 (Sp ℂ)) τ q)) → ∀ (f₁ f₂ : A.t.G ⟶ B.t.G), Serre.IsLinearHom A.t.act B.t.act f₁ → Serre.IsLinearHom A.t.act B.t.act f₂ → ∃ g : 𝓞 E, WeilEq B.t.PP.L f₁ f₂ A.t.PP.L (A.t.act.act g) (𝟙 _) (𝟙 (Sp ℂ)) := by sorry
