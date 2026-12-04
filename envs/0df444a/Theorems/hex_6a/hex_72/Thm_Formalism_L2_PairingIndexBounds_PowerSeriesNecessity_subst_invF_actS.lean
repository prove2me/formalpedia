-- Prove2me | Theorems.hex_6a.hex_72.Thm_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_subst_invF_actS
-- name    : Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.subst_invF_actS
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T00:19:31.54091+00:00
-- url     : https://prove2.me/theorems/6a72c39e-8fd0-52ef-a7c2-dd75df08ec52
-- title:
--   Power Series Necessity: subst inv F act S
-- statement:
--   The Power Series Necessity construction uses the subst inv F act S property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/PendingAdmissibility/LocalFDerivAdmissibility/SubstInvFActS.lean#L59-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/PendingAdmissibility/LocalFDerivAdmissibility/SubstInvFActS.lean#L59-L95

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

theorem Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.subst_invF_actS (X : Sys p) (Kc : Type) [Field Kc] [Algebra (Formalism.MainNotions.FormalGroupSystem.K0 p) Kc] [Algebra X.G.Kf Kc] {j : ℕ}
    {La : X.Lt j} {La' : X.Lt (j + 1)} {L0 : (X.Pj j).Tup} (γ : (X.Lv.lev j La.1).Γ)
    (h : La.2 = (X.Lv.lev j La.1).smul γ L0) (φ : Frm X j La La') (z : X.ZA j) :
    MvPowerSeries.subst (invF Kc φ) (actS X Kc j (gamAt X j La.1 γ) z) = invF Kc (frmMove X γ h φ) z := by sorry
