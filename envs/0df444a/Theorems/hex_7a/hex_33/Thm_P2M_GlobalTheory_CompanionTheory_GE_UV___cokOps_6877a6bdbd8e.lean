-- Prove2me | Theorems.hex_7a.hex_33.Thm_P2M_GlobalTheory_CompanionTheory_GE_UV___cokOps_6877a6bdbd8e
-- name    : P2M_GlobalTheory_CompanionTheory_GE_UV___cokOps_6877a6bdbd8e
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T23:14:39.00007+00:00
-- url     : https://prove2.me/theorems/7a332719-5138-59fd-af2d-572b5a1c4aa2
-- title:
--   P2 M Global Theory Companion Theory GE UV   cok Ops 6877a6bdbd8e: P2 M Global Theory Companion Theory GE UV   cok Ops 6877a6bdbd8e
-- statement:
--   The P2 M Global Theory Companion Theory GE UV   cok Ops 6877a6bdbd8e construction uses the P2 M Global Theory Companion Theory GE UV   cok Ops 6877a6bdbd8e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CokernelSequenceOperatorSequence.lean#L11-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/CokernelSequenceOperatorSequence.lean#L11-L16

import Mathlib
import Definitions.hex_d9.hex_a9.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_KerOpsComm
import Definitions.hex_dd.hex_df.Def_GroundTheory_ArithmeticGeometry_SchemeCohomology_ProperCohomology_CokernelCoherent
import Definitions.hex_2f.hex_7e.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_CokernelSequenceOperatorSequence
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits AlgebraicGeometry GroundTheory.Arith.SchemeCoh GlobalTheory.CompanionTheory.GE
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.GE GlobalTheory.CompanionTheory.GE.UV

theorem P2M_GlobalTheory_CompanionTheory_GE_UV___cokOps_6877a6bdbd8e {X : Scheme.{0}} {k : ℕ} {M : ℕ → X.Modules}
    {T : Fin (k + 1) → ∀ e, M e ⟶ M (e + 1)}
    (hc : ∀ i j e, T i e ≫ T j (e + 1) = T j e ≫ T i (e + 1)) (i : Fin k) (e : ℕ) :
    cokernel.π (T (Fin.last k) e) ≫ cokOps hc i e =
      T i.castSucc (e + 1) ≫ cokernel.π (T (Fin.last k) (e + 1)) := by sorry

alias «GlobalTheory».«CompanionTheory».«GE».«UV».«π_cokOps» := P2M_GlobalTheory_CompanionTheory_GE_UV___cokOps_6877a6bdbd8e
