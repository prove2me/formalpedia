-- Prove2me | Theorems.hex_69.hex_be.Thm_GlobalTheory_CompanionTheory_BZMirJac_equiv_of_common_quotient
-- name    : GlobalTheory.CompanionTheory.BZMirJac.equiv_of_common_quotient
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T07:14:40.56189+00:00
-- url     : https://prove2.me/theorems/69be0e09-54a4-5b04-8bf7-cd55238e1192
-- title:
--   BZMir Jac: equiv of common quotient
-- statement:
--   The BZMir Jac construction uses the equiv of common quotient property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerCharEqOneOfMemUnipRad.lean#L18-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/DerCharEqOneOfMemUnipRad.lean#L18-L36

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
variable {M V X Y : Type} [Group M] [AddCommGroup V] [Module ℂ V] [AddCommGroup X] [Module ℂ X]
  [AddCommGroup Y] [Module ℂ Y]

theorem GlobalTheory.CompanionTheory.BZMirJac.equiv_of_common_quotient (ρ : Representation ℂ M X) (σ : Representation ℂ M Y) (T : M → V → V)
    (p : V →ₗ[ℂ] X) (q : V →ₗ[ℂ] Y) (hp : Function.Surjective p) (hq : Function.Surjective q)
    (hk : LinearMap.ker p = LinearMap.ker q) (hpT : ∀ m v, p (T m v) = ρ m (p v))
    (hqT : ∀ m v, q (T m v) = σ m (q v)) : Nonempty (ρ.Equiv σ) := by sorry
