-- Prove2me | Theorems.hex_4f.hex_2f.Thm_Formalism_L2_PairingIndexBounds_PowerSeriesNecessity_applyD_C_mul
-- name    : Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.applyD_C_mul
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T00:45:21.826655+00:00
-- url     : https://prove2.me/theorems/4f2f541b-d857-5871-83cd-8ffadb8ddd13
-- title:
--   Power Series Necessity: apply D C mul
-- statement:
--   The Power Series Necessity construction uses the apply D C mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/PendingAdmissibility/LocalFDerivAdmissibility/AdmRed.lean#L97-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/PendingAdmissibility/LocalFDerivAdmissibility/AdmRed.lean#L97-L103

import Definitions.hex_b9.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_RepRed
import Definitions.hex_6c.hex_89.Def_Formalism_LocalToGlobal_PairingIndexBounds_PendingAdmissibility_LocalFDerivAdmissibility_AdmRed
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

theorem Formalism.L2.PairingIndexBounds.PowerSeriesNecessity.applyD_C_mul {σ τ Kc : Type} [Field Kc] (P : MvPolynomial σ (MvPolynomial τ ℤ)) (c : Kc)
    (f : MvPowerSeries σ Kc) : applyD P (MvPowerSeries.C c * f) = c • applyD P f := by sorry
