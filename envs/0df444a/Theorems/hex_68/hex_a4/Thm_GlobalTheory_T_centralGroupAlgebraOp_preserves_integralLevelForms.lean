-- Prove2me | Theorems.hex_68.hex_a4.Thm_GlobalTheory_T_centralGroupAlgebraOp_preserves_integralLevelForms
-- name    : GlobalTheory.T.centralGroupAlgebraOp_preserves_integralLevelForms
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T01:48:32.361757+00:00
-- url     : https://prove2.me/theorems/68a41e19-d760-4996-9bd7-469acbed35d9
-- title:
--   T: central Group Algebra Op preserves integral Level Forms
-- statement:
--   The T construction uses the central Group Algebra Op preserves integral Level Forms property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CentralGroupAlgebraOpPreservesIntegralLevelFormsStatement.lean#L8-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/CentralGroupAlgebraOpPreservesIntegralLevelFormsStatement.lean#L8-L13

import Mathlib
import Definitions.hex_a2.hex_4e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CentralGroupAlgebraOpPreservesIntegralLevelForms
import Mathlib
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_d9.hex_0c.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CentralGroupAlgebraOpPreservesIntegralLevelFormsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
open scoped Matrix ComplexOrder
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.centralGroupAlgebraOp_preserves_integralLevelForms : ∀ (K : Type) [Field K] [NumberField K] [StarRing K] (v0 : NumberField.InfinitePlace K), Formalism.DivisionValues.IsConjAt v0 →
    ∀ (S : Formalism.L2.DIV.CSD K), (S.H.map v0.embedding).PosDef →
    ∀ (G : Type) [Group G] [Fintype G] (r : Representation K G S.Forms), S.ActGood r →
    ∀ (P : Subgroup G) (ψ : P →* Kˣ) (a : MonoidAlgebra K G), (∀ b, a * b = b * a) → (∀ t : G, ∃ n : ℤ, a.coeff t = n) →
    ∀ x ∈ S.lvlNab r P ψ, (S.lvlOp r P ψ a).mulVec x ∈ S.lvlNab r P ψ := by sorry
