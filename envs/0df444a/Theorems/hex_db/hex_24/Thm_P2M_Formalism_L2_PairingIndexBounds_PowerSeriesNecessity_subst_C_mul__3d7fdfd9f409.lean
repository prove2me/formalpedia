-- Prove2me | Theorems.hex_db.hex_24.Thm_P2M_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_subst_C_mul__3d7fdfd9f409
-- name    : P2M_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_subst_C_mul__3d7fdfd9f409
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T00:21:10.424522+00:00
-- url     : https://prove2.me/theorems/db2467b1-915a-5a67-bdfb-2ccef64beeff
-- title:
--   P2 M Formalism L2 Pairing Index Bounds Power Series Necessity subst C mul  3d7fdfd9f409: P2 M Formalism L2 Pairing Index Bounds Power Series Necessity subst C mul  3d7fdfd9f409
-- statement:
--   The P2 M Formalism L2 Pairing Index Bounds Power Series Necessity subst C mul  3d7fdfd9f409 construction uses the P2 M Formalism L2 Pairing Index Bounds Power Series Necessity subst C mul  3d7fdfd9f409 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/PendingAdmissibility/LocalFDerivAdmissibility/AdmTwoPendantIff.lean#L11-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/PendingAdmissibility/LocalFDerivAdmissibility/AdmTwoPendantIff.lean#L11-L13

import Definitions.hex_a7.hex_6d.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_CentralCharacterOfAdmTwo
import Definitions.hex_0e.hex_28.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_AdmTwoPendantIff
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
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.PowerSeriesNecessity
variable {p : ℕ} [Fact p.Prime]

theorem P2M_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_subst_C_mul__3d7fdfd9f409 {σ τ R : Type} [CommRing R] {a : σ → MvPowerSeries τ R} (ha : MvPowerSeries.HasSubst a) (c : R)
    (f : MvPowerSeries σ R) : MvPowerSeries.subst a (MvPowerSeries.C c * f) = MvPowerSeries.C c * MvPowerSeries.subst a f := by sorry

alias «Formalism».«L2».«PairingIndexBounds».«PowerSeriesNecessity».«subst_C_mul'» := P2M_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_subst_C_mul__3d7fdfd9f409
