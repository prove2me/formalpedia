-- Prove2me | Theorems.hex_da.hex_fd.Thm_Formalism_ELL_WeierstrassChordSeries_X_ne
-- name    : Formalism.ELL.WeierstrassChordSeries.X_ne
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:20:01.029793+00:00
-- url     : https://prove2.me/theorems/dafdb703-4d61-4103-bd8a-f104d60f7972
-- title:
--   Weierstrass Chord Series: X ne
-- statement:
--   The Weierstrass Chord Series construction uses the X ne property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/WChord.lean#L651-L657
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/WChord.lean#L651-L657

import Definitions.hex_e6.hex_f7.Def_Formalism_EllipticTorsion_WChordSeries
import Definitions.hex_eb.hex_c2.Def_Formalism_EllipticTorsion_EllipticTorsionProofs_WChord
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open PowerSeries
universe u
noncomputable section
open Formalism Formalism.ELL
open Formalism.ELL.WeierstrassChordSeries
variable {K : Type u} [Field K]
local notation "L" i => MvPowerSeries.coeff (Finsupp.single i 1)
local notation "cc" => MvPowerSeries.constantCoeff
variable (W : WeierstrassCurve K) (w : PowerSeries K)
variable {W w}

theorem Formalism.ELL.WeierstrassChordSeries.X_ne : (MvPowerSeries.X 0 : MvPowerSeries (Fin 2) K) ≠ MvPowerSeries.X 1 := by sorry
