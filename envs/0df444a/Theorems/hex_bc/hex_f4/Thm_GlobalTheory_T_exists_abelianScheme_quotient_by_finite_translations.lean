-- Prove2me | Theorems.hex_bc.hex_f4.Thm_GlobalTheory_T_exists_abelianScheme_quotient_by_finite_translations
-- name    : GlobalTheory.T.exists_abelianScheme_quotient_by_finite_translations
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T23:04:00.800945+00:00
-- url     : https://prove2.me/theorems/bcf44df5-4bfe-54ed-ab23-05d264a09713
-- title:
--   T: exists abelian Scheme quotient by finite translations
-- statement:
--   The T construction uses the exists abelian Scheme quotient by finite translations property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAbelianSchemeQuotientByFiniteTranslationsStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsAbelianSchemeQuotientByFiniteTranslationsStatement.lean#L7-L8

import Mathlib
import Definitions.hex_49.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianSchemeQuotientByFiniteTranslations
import Definitions.hex_56.hex_16.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CompEqOneOfTransl
import Definitions.hex_f4.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsAbelianSchemeQuotientByFiniteTranslationsStatement
import Theorems.hex_20.hex_77.Thm_P2M_UpperTheory_Reformulated_B_FiniteTypeDescent_main__3dbb7f300c14

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_abelianScheme_quotient_by_finite_translations : ∀ (S : Scheme.{0}) (A : Over S) [GrpObj A] [IsCommMonObj A] (L : LB A.left) (H : Subgroup (𝟙_ (Over S) ⟶ A)), IsAbelianScheme A → L.IsLB → Out.RelAmple A L → Finite H → (∀ (κ : Type) [Field κ] [IsAlgClosed κ] (x : Sp κ ⟶ S) (h : 𝟙_ (Over S) ⟶ A), h ∈ H → toUnit (Over.mk x) ≫ h = 1 → h = 1) → ∃ (A' : Over S) (_ : GrpObj A') (_ : IsCommMonObj A') (ψ : A ⟶ A'), IsAbelianScheme A' ∧ IsMonHom ψ ∧ GlobalTheory.ZM.IsGaloisCover H (fun h => (GlobalTheory.UPel.HT.Hecke.transl h.1).left) ψ.left := by sorry
