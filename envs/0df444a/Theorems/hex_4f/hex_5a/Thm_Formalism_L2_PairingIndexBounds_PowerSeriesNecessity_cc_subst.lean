-- Prove2me | Theorems.hex_4f.hex_5a.Thm_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_cc_subst
-- name    : Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.cc_subst
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T18:33:27.340033+00:00
-- url     : https://prove2.me/theorems/4f5a7f3a-53e6-4905-a947-7734fbdce62c
-- title:
--   Power Series Necessity: cc subst
-- statement:
--   The Power Series Necessity construction uses the cc subst property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/PendingAdmissibility/LocalFDerivAdmissibility/CcMemOfK1loc.lean#L11-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/PendingAdmissibility/LocalFDerivAdmissibility/CcMemOfK1loc.lean#L11-L25

import Definitions.hex_1b.hex_09.Def_Formalism_SharpRestriction_GrowthBounds_FormalGroupSystem
import Definitions.hex_ca.hex_7a.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_CcMemOfK1loc
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
variable {p : ℕ} [Fact p.Prime]

theorem Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.cc_subst {σ τ R : Type} [CommRing R] {a : σ → MvPowerSeries τ R} (ha : MvPowerSeries.HasSubst a)
    (h0 : ∀ i, MvPowerSeries.constantCoeff (a i) = 0) (f : MvPowerSeries σ R) :
    MvPowerSeries.constantCoeff (MvPowerSeries.subst a f) = MvPowerSeries.constantCoeff f := by sorry
