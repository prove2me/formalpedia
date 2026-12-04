-- Prove2me | Theorems.hex_cf.hex_e2.Thm_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_thA_SA
-- name    : Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.thA_SA
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:26:20.991106+00:00
-- url     : https://prove2.me/theorems/cfe23dd4-6287-53ac-9a6e-bd7a55590432
-- title:
--   Power Series Necessity: th A SA
-- statement:
--   The Power Series Necessity construction uses the th A SA property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/PendingAdmissibility/LocalFDerivAdmissibility/SubstInvFActS.lean#L97-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/PendingAdmissibility/LocalFDerivAdmissibility/SubstInvFActS.lean#L97-L107

import Definitions.hex_0e.hex_28.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_AdmTwoPendantIff
import Definitions.hex_69.hex_8f.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_SubstInvFActS
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.L2.G.Pend
open scoped Kronecker Matrix
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
variable {p : ℕ} [Fact p.Prime]

theorem Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.thA_SA (X : Sys p) (Kc : Type) [Field Kc] [Algebra (Formalism.MainNotions.FormalGroupSystem.K0 p) Kc] [Algebra X.G.Kf Kc] {j : ℕ}
    {La : X.Lt j} {La' : X.Lt (j + 1)} {L0 : (X.Pj j).Tup} (γ : (X.Lv.lev j La.1).Γ)
    (h : La.2 = (X.Lv.lev j La.1).smul γ L0) (φ : Frm X j La La') (f : MvPowerSeries (X.ZA j) Kc) :
    thA Kc φ (SA X Kc j (gamAt X j La.1 γ) f) = thA Kc (frmMove X γ h φ) f := by sorry
