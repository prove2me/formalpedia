-- Prove2me | Theorems.hex_6b.hex_be.Thm_Formalism_L2_PairingIndexBounds_Eq_eqP
-- name    : Formalism.L2.PairingIndexBounds.Eq.eqP
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T15:57:50.282539+00:00
-- url     : https://prove2.me/theorems/6bbec94c-2f6d-5d83-aba7-3143a2868ad8
-- title:
--   Eq: eq P
-- statement:
--   The Eq construction uses the eq P property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/EqPOf.lean#L18-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/EqPOf.lean#L18-L21

import Definitions.hex_96.hex_16.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_PullIopOf
import Definitions.hex_75.hex_7d.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_IsAdmissibleFlagPairOfUnitriangularLeftAutomorph
import Definitions.hex_0e.hex_bf.Def_Formalism_LocalToGlobal_PairingIndexBounds_SplitPairEquations_EqPOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Formalism.BasicNotions Classical
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Eq
open Formalism.MainNotions
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}

theorem Formalism.L2.PairingIndexBounds.Eq.eqP (B : Ker.Base D cc δ) (hcc : TaylorLogMetric.IsCurveIdeal D cc) (hδ : TaylorLogMetric.IsDiscriminantTwelfthRootOfIdealLattice D cc δ) (hδ0 : δ ≠ 0)
    (hS : B.StdOK) (χ : TaylorLogMetric.IdE D → ℂ) (hχ : TaylorLogMetric.IsChi D χ)
    (hSq : SqP D B.tor) (hTL : Tr0L D B.tor) (hTR : Tr0R D B.tor) (hJ1 : J1 B) (hJ2 : J2 B) : B.EqP χ := by sorry
