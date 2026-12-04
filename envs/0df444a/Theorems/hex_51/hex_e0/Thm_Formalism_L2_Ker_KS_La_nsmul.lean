-- Prove2me | Theorems.hex_51.hex_e0.Thm_Formalism_L2_Ker_KS_La_nsmul
-- name    : Formalism.L2.Ker.KS.La_nsmul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T18:23:29.856768+00:00
-- url     : https://prove2.me/theorems/51e0faf6-ef96-5c6a-ab8c-8767fa5505be
-- title:
--   KS: La nsmul
-- statement:
--   The KS construction uses the La nsmul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/SelfDualLatticeNorms/LocNormAmbOfOf.lean#L165-L180
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/SelfDualLatticeNorms/LocNormAmbOfOf.lean#L165-L180

import Definitions.hex_1e.hex_5c.Def_Formalism_LocalToGlobal_KernelLattices_KerStd
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_04.hex_89.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_StdOK
import Definitions.hex_81.hex_ec.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_LinkThetaStatementFamily
import Definitions.hex_42.hex_99.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_SelfDualLatticeNorms_LocNormAmbOfOf
import Theorems.hex_61.hex_7b.Thm_Formalism_L2_Th1_H_InterReps_of
import Theorems.hex_07.hex_a9.Thm_Formalism_L2_Th1_H_cosetRepsExist
import Theorems.hex_35.hex_32.Thm_Formalism_L2_Th1_H_semicharacterHom

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions
open Formalism Formalism.L2 Formalism.L2.Ker Formalism.L2.Ker.KS
open Formalism.MainNotions Formalism.L2.Col
open Formalism.L2.Th1.H (Sesq IsHerm IsPosDef altE opU dualLat IsSelfDual IsSemiChar fixedBy sumU IsReps relIdx inter Th IsLat matH alphaQ
  CmOK cosetRepsExist InterReps_of semicharacterHom)
open Formalism.L2.Th1.GD (LocNorm)
open Formalism.L2.AlgTh (hSc hPow latPow fnPow LocNormScale LocNormPow LocNormInter)
variable {D : D7} {N N' : ℕ}

theorem Formalism.L2.Ker.KS.La_nsmul (cc : Ideal (𝓞 D.host.K)) (δ : ℂ) (s : ℕ) {L₁ L₂ : Submodule (𝓞 D.host.E) (Fin N → D.host.E)}
    {L₁' L₂' : Submodule (𝓞 D.host.E) (Fin N' → D.host.E)}
    (h : ∀ A : Matrix (Fin N') (Fin N) D.host.E, (∀ x ∈ L₂, A.mulVec x ∈ L₂') → ∀ x ∈ L₁, (s • A).mulVec x ∈ L₁')
    {z : TaylorLogMetric.VC D N N'} (hz : z ∈ TaylorLogMetric.La D (TaylorLogMetric.tor0 D cc δ) L₂ L₂') : s • z ∈ TaylorLogMetric.La D (TaylorLogMetric.tor0 D cc δ) L₁ L₁' := by sorry
