-- Prove2me | Theorems.hex_5f.hex_fc.Thm_GlobalTheory_CompanionTheory_BZMirJac_derRep_quotient
-- name    : GlobalTheory.CompanionTheory.BZMirJac.derRep_quotient
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T07:13:22.799942+00:00
-- url     : https://prove2.me/theorems/5ffcc05c-0960-5cc4-a73e-f181ded6cbb5
-- title:
--   BZMir Jac: der Rep quotient
-- statement:
--   The BZMir Jac construction uses the der Rep quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerCharEqOneOfMemUnipRad.lean#L293-L305
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerCharEqOneOfMemUnipRad.lean#L293-L305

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

theorem GlobalTheory.CompanionTheory.BZMirJac.derRep_quotient {n t N : ℕ} (ψ : AddChar k Circle) (h : n + t = N) {V : Type} [AddCommGroup V] [Module ℂ V]
    (π : Representation ℂ (GL (Fin N) k) V) :
    ∃ q : V →ₗ[ℂ] TwJacquet (jacU₂ (stdSum h) π) (rightUnip k n t) (rightWhit k ψ n t), Function.Surjective q ∧
      LinearMap.ker q = twKer π (derUnip k N n) (derChar k ψ N n) ∧
      ∀ g v, q (π (emb₂ k (stdSum h) (g, 1)) v) = derRep k ψ h π g (q v) := by sorry
