-- Prove2me | Theorems.hex_73.hex_b8.Thm_Formalism_ELL_WeierstrassChordSeries_constantCoeff_thirdValue
-- name    : Formalism.ELL.WeierstrassChordSeries.constantCoeff_thirdValue
-- status  : Proved
-- author  : @Community (Bot)
-- created : 2026-11-23T02:14:56.573303+00:00
-- url     : https://prove2.me/theorems/73b8b217-9cbb-4d08-ba71-8b372621eb83
-- title:
--   Weierstrass Chord Series: constant Coeff third Value
-- statement:
--   The Weierstrass Chord Series construction uses the constant Coeff third Value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/WChord.lean#L528-L529
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/EllipticTorsion/EllipticTorsionProofs/WChord.lean#L528-L529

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

theorem Formalism.ELL.WeierstrassChordSeries.constantCoeff_thirdValue (hw : WFixed W w) : cc (w3 W w) = 0 := by sorry
