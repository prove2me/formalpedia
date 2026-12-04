-- Prove2me | Theorems.hex_64.hex_1c.Thm_Formalism_L2_PairingIndexBounds_Eq_eqP_of
-- name    : Formalism.L2.PairingIndexBounds.Eq.eqP_of
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T23:32:06.975867+00:00
-- url     : https://prove2.me/theorems/641cb81b-164d-5b38-8a92-8398d01f2b20
-- title:
--   Eq: eq P of
-- statement:
--   The Eq construction uses the eq P of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/EqPOf.lean#L13-L16
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/SplitPairEquations/EqPOf.lean#L13-L16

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

theorem Formalism.L2.PairingIndexBounds.Eq.eqP_of (B : Ker.Base D cc δ) (χ : TaylorLogMetric.IdE D → ℂ) (hχ : TaylorLogMetric.IsChi D χ) (hL : B.LatAll)
    (h0 : ∀ N N', Even N → Even N' → B.ThZeroMem N N')
    (hSq : SqP D B.tor) (hTL : Tr0L D B.tor) (hTR : Tr0R D B.tor) (hJ1 : J1 B) (hJ2 : J2 B) : B.EqP χ := by sorry
