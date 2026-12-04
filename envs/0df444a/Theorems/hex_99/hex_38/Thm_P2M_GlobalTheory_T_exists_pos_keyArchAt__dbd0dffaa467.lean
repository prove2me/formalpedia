-- Prove2me | Theorems.hex_99.hex_38.Thm_P2M_GlobalTheory_T_exists_pos_keyArchAt__dbd0dffaa467
-- name    : P2M_GlobalTheory_T_exists_pos_keyArchAt__dbd0dffaa467
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T04:14:14.780773+00:00
-- url     : https://prove2.me/theorems/99380e6e-0c98-553f-82fd-35ef4b755d77
-- title:
--   P2 M Global Theory T exists pos key Arch At  dbd0dffaa467: P2 M Global Theory T exists pos key Arch At  dbd0dffaa467
-- statement:
--   The P2 M Global Theory T exists pos key Arch At  dbd0dffaa467 construction uses the P2 M Global Theory T exists pos key Arch At  dbd0dffaa467 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsPosKeyArchAtStatement.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/CubicalLineBundles/ExistsPosKeyArchAtStatement.lean#L12-L13

import Mathlib
import Definitions.hex_36.hex_06.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPosKeyArchAt
import Definitions.hex_0a.hex_11.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_LamLetters
import Definitions.hex_18.hex_26.Def_Development_AbelianVarietyTheory_Definitions_CMLattices_ExistsIsThetaDegOfIsLocalModel
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_aa.hex_8e.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPosKeyArchAtStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsDedekindDomain
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.GeometryOfNumbersTheory Formalism.L2.LamCM
open scoped CategoryTheory.Obj ComplexOrder
open GlobalTheory GlobalTheory.CM GlobalTheory.LamF
set_option maxHeartbeats 1000000

theorem P2M_GlobalTheory_T_exists_pos_keyArchAt__dbd0dffaa467 : ThetaUnifAV → ∀ (K : Type) [Field K] [NumberField K] (x : KeyIn K) (σ : K →+* ℂ), ∃ t n : ℝ, 0 < t ∧ 0 < n ∧ ∀ T abelian₂ : MLine K, T.n σ = t → abelian₂.n σ = n → KeyArchAt x T abelian₂ σ := by sorry

alias «GlobalTheory».«T».«exists_pos_keyArchAt'» := P2M_GlobalTheory_T_exists_pos_keyArchAt__dbd0dffaa467
