-- Prove2me | Theorems.hex_6b.hex_1d.Thm_QEC_Locality_BKQLDPCFamily_encodedQubits_cast_le_cMax_logarithmic_gap_bound
-- name    : QEC.Locality.BKQLDPCFamily.encodedQubits_cast_le_cMax_logarithmic_gap_bound
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-06T12:50:16.856731+00:00
-- url     : https://prove2.me/theorems/6b1d4a63-41c2-414f-b402-3eecf646ee1d
-- title:
--   BKQLDPCFamily: encoded Qubits cast le c Max logarithmic gap bound
-- statement:
--   The actual two-pass BK construction has a logarithmic coefficient under the
--   visible Lean-QEC `gamma`-gap on the measured exponent.  This does not derive
--   the gap from the pointwise strict inequality `cMax < 1`.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Locality/ConnectivityTradeoff/TwoPassDimension.lean#L240-L286
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Locality/ConnectivityTradeoff/TwoPassDimension.lean#L240-L286

import Definitions.hex_85.hex_f4.Def_QEC_Locality_ConnectivityTradeoff_QuantitativeRecurrence
import Definitions.hex_dd.hex_7d.Def_QEC_Locality_CorrectableRegions_TwoCorrectableRegionsDimension
import Definitions.hex_c0.hex_71.Def_QEC_Locality_ConnectivityTradeoff_TwoPassDimension
set_option autoImplicit false
noncomputable section
open QEC QEC.Locality
universe u v
open QEC.Locality.BKQLDPCFamily
variable {iota : Nat → Type u} {kappa : Nat → Type v}
variable [∀ n, Fintype (iota n)] [∀ n, DecidableEq (iota n)]
variable [∀ n, Fintype (kappa n)]

theorem QEC.Locality.BKQLDPCFamily.encodedQubits_cast_le_cMax_logarithmic_gap_bound
    (family : BKQLDPCFamily iota kappa) (i : family.Index)
    {gamma : ℝ} (hgamma : 0 < gamma)
    (hgap : gamma ≤ (1 - family.cMax i) * Real.log i.1) :
    (family.encodedQubits i.1 : ℝ) ≤
      ((3 * Real.log i.1 / (bkEntropyGap * gamma)) *
          (3 * Real.log i.1 / (bkEntropyGap * gamma))) * i.1 /
        (((family.distance i.1 : ℝ) ^ (1 - family.cMax i)) *
          ((family.distance i.1 : ℝ) ^ (1 - family.cMax i))) := by sorry
