-- Prove2me | Theorems.hex_75.hex_60.Thm_P2M_GlobalTheory_CompanionTheory_BZMirJac_jacU__eq_twAct_740a3b445b24
-- name    : P2M_GlobalTheory_CompanionTheory_BZMirJac_jacU__eq_twAct_740a3b445b24
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T07:15:34.565918+00:00
-- url     : https://prove2.me/theorems/756070ef-a4f9-5050-a18c-e85aff83428d
-- title:
--   P2 M Global Theory Companion Theory BZMir Jac jac U  eq tw Act 740a3b445b24: P2 M Global Theory Companion Theory BZMir Jac jac U  eq tw Act 740a3b445b24
-- statement:
--   The P2 M Global Theory Companion Theory BZMir Jac jac U  eq tw Act 740a3b445b24 construction uses the P2 M Global Theory Companion Theory BZMir Jac jac U  eq tw Act 740a3b445b24 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerCharEqOneOfMemUnipRad.lean#L288-L291
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerCharEqOneOfMemUnipRad.lean#L288-L291

import Mathlib
import Definitions.hex_dd.hex_db.Def_Development_WeilBound_CoreStatements_TemperedRepresentationTheory_MirabolicDerivatives_UnipotentDerivatives_RightWhit
import Definitions.hex_0f.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MirabolicTwistedKernelDerivativeZero
import Definitions.hex_8e.hex_ae.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_TwistedJacquetPhiMinusEquiv
import Definitions.hex_f9.hex_ca.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_RestrictionMirabolicTwistedKernel
import Definitions.hex_9f.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_DerCharEqOneOfMemUnipRad
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.LocGL GlobalTheory.BZMir
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.BZMirJac
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_CompanionTheory_BZMirJac_jacU__eq_twAct_740a3b445b24 {n t N : ℕ} (h : n + t = N) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V) :
    jacU₂ (stdSum h) π = twAct π (unipRad k (two (stdSum h))) 1 (emb₂ k (stdSum h)) (emb_stab h) := by sorry

alias «GlobalTheory».«CompanionTheory».«BZMirJac».«jacU₂_eq_twAct» := P2M_GlobalTheory_CompanionTheory_BZMirJac_jacU__eq_twAct_740a3b445b24
