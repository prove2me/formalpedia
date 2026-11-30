-- Prove2me | Theorems.hex_b3.hex_da.Thm_GlobalTheory_T_blockDet_mem_heckeAlgebra_of_heckeSpan
-- name    : GlobalTheory.T.blockDet_mem_heckeAlgebra_of_heckeSpan
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T02:18:13.696829+00:00
-- url     : https://prove2.me/theorems/b3da4994-6a11-57c2-8039-29a684f0d113
-- title:
--   T: block Det mem hecke Algebra of hecke Span
-- statement:
--   The T construction uses the block Det mem hecke Algebra of hecke Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlockDetMemHeckeAlgebraOfHeckeSpanStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/BlockDetMemHeckeAlgebraOfHeckeSpanStatement.lean#L7-L8

import Mathlib
import Definitions.hex_03.hex_33.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDetMemHeckeAlgebraOfHeckeSpan
import Definitions.hex_e6.hex_13.Def_Development_AbelianVarietyTheory_BlockTheory_NonGaloisCusps_ResidualConstruction
import Definitions.hex_59.hex_54.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_MemSpanRingCornerIdealModuleIff
import Definitions.hex_51.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BlockDetMemHeckeAlgebraOfHeckeSpanStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N GlobalTheory.IndefiniteRowSideFullHecke.CongruenceModuleMatrices GlobalTheory.SpanRing
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.blockDet_mem_heckeAlgebra_of_heckeSpan : ∀ {Γ X O : Type} [Group Γ] [CommRing O] {n : ℕ} (T : Subalgebra O (X → O)) (rep : X → (Γ →* GL (Fin n) O)), CharPolyIn T rep → ∀ (g : ℕ) (Θ : Fin g → Fin g → X → Matrix (Fin n) (Fin n) O), (∀ p q, InRing T rep (Θ p q)) → (fun x => Matrix.det (Matrix.of fun (pa qb : Fin g × Fin n) => Θ pa.1 qb.1 x pa.2 qb.2)) ∈ T := by sorry
