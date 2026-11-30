-- Prove2me | Theorems.hex_89.hex_da.Thm_GlobalTheory_T_twistedProjector_idempotent_of_groupAlgebra_idem
-- name    : GlobalTheory.T.twistedProjector_idempotent_of_groupAlgebra_idem
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T01:39:17.148481+00:00
-- url     : https://prove2.me/theorems/89da59cd-d423-4849-965c-8ba7b7fb7137
-- title:
--   T: twisted Projector idempotent of group Algebra idem
-- statement:
--   The T construction uses the twisted Projector idempotent of group Algebra idem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedProjectorIdempotentOfGroupAlgebraIdemStatement.lean#L7-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/TwistedProjectorIdempotentOfGroupAlgebraIdemStatement.lean#L7-L13

import Mathlib
import Definitions.hex_fb.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedProjectorIdempotentOfGroupAlgebraIdem
import Mathlib
import Definitions.hex_bc.hex_46.Def_Formalism_LocalToGlobal_IndefiniteReal_GramCEqTranspose
import Definitions.hex_09.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TwistedProjectorIdempotentOfGroupAlgebraIdemStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.twistedProjector_idempotent_of_groupAlgebra_idem : ∀ {LL Ks : Type} [Field LL] [NumberField LL] [Field Ks] [NumberField Ks] [Algebra Ks LL]
    {WL : Type} [AddCommGroup WL] [Module LL WL] [Module Ks WL] [IsScalarTower Ks LL WL]
    [Module (𝓞 LL) WL] [IsScalarTower (𝓞 LL) LL WL] [Module (𝓞 Ks) WL] [IsScalarTower (𝓞 Ks) Ks WL]
    {W : (LL →+* ℂ) → Type} [∀ σ, NormedAddCommGroup (W σ)] [∀ σ, InnerProductSpace ℂ (W σ)]
    {G0 : Type} [Group G0] [Fintype G0] (A : Formalism.IndefR.Arith.FormsL LL Ks WL W G0) (eC : G0 → LL),
    (∀ k, ∑ g, eC g * eC (g⁻¹ * k) = eC k) → A.eOp eC ∘ₗ A.eOp eC = A.eOp eC := by sorry
