-- Prove2me | Theorems.hex_c7.hex_29.Thm_GlobalTheory_T_comparisonMap_intertwines_groupAlgebra_action
-- name    : GlobalTheory.T.comparisonMap_intertwines_groupAlgebra_action
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T11:25:31.075126+00:00
-- url     : https://prove2.me/theorems/c72969be-a0a3-5349-8452-70064918b328
-- title:
--   T: comparison Map intertwines group Algebra action
-- statement:
--   The T construction uses the comparison Map intertwines group Algebra action property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComparisonMapIntertwinesGroupAlgebraActionStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/ComparisonMapIntertwinesGroupAlgebraActionStatement.lean#L8-L9

import Mathlib
import Definitions.hex_52.hex_1f.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComparisonMapIntertwinesGroupAlgebraAction
import Definitions.hex_48.hex_de.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_CoeffRingsHaveRootsOfUnity
import Definitions.hex_c5.hex_51.Def_Formalism_SharpRestriction_LevelLetterCocycles_EndomorphismIndexBound
import Definitions.hex_ab.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ComparisonMapIntertwinesGroupAlgebraActionStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism Formalism.MainNotions Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.MainNotions.N Formalism.WeaklyAdmissibleFiltrations Formalism.L2 NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Module Polynomial GlobalTheory.Pass GlobalTheory.PendOf Formalism.MainNotions.PairedCharacterCondition
open scoped TensorProduct
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.comparisonMap_intertwines_groupAlgebra_action : ∀ (D : D7) (i : D.nd.Loc) (S : Sec D i), OnMtPreservesTypeV D → ∀ (c : MonoidAlgebra ℂ (G0g D.nd)) (x y : D.what₂.MtL (D.nd.mu i) (D.nd.j i)), D.what₂.jMt _ _ y = D.ntypes.onMt (D.nd.mu i) (D.nd.j i) c (D.what₂.jMt _ _ x) → S.Φ (D.nd.prMt i y) = D.ntypes.onMt (D.nd.mu i) (D.nd.j i) c (S.Φ (D.nd.prMt i x)) := by sorry
