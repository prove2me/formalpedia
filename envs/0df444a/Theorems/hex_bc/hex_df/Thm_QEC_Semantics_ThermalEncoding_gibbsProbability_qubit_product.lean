-- Prove2me | Theorems.hex_bc.hex_df.Thm_QEC_Semantics_ThermalEncoding_gibbsProbability_qubit_product
-- name    : QEC.Semantics.ThermalEncoding.gibbsProbability_qubit_product
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-05T11:23:24.229603+00:00
-- url     : https://prove2.me/theorems/bcdf8f48-c962-49e8-8afb-972e2cdf9c9d
-- title:
--   Thermal Encoding: gibbs Probability qubit product
-- statement:
--   The Thermal Encoding construction uses the gibbs Probability qubit product property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Semantics/Dynamics/ThermalEncoding.lean#L302-L308
-- source:
--   https://github.com/QudeLeap/Lean-QECert/blob/4a64933303628b4f94c4567347e86636853f64a4/QEC/Semantics/Dynamics/ThermalEncoding.lean#L302-L308

import Definitions.hex_dc.hex_b1.Def_QEC_Semantics_Channels_Core
import Definitions.hex_b2.hex_e9.Def_QEC_Semantics_Entropy_Purification
import Definitions.hex_67.hex_d7.Def_QEC_Semantics_Channels_Kraus
import Definitions.hex_e1.hex_45.Def_QEC_Semantics_Core_Qubit
import Mathlib.Analysis.InnerProductSpace.Rayleigh
import Definitions.hex_92.hex_50.Def_QEC_Semantics_Dynamics_ThermalEncoding
set_option autoImplicit false
noncomputable section
open QEC
open QEC.Semantics
open QEC.Semantics.ThermalEncoding
open Classical
open scoped BigOperators ComplexOrder TensorProduct
variable {H : Type}
variable [NormedAddCommGroup H] [InnerProductSpace Complex H] [FiniteQuantumSystem H]

theorem QEC.Semantics.ThermalEncoding.gibbsProbability_qubit_product {ι : Type} [Fintype ι] [Nonempty ι]
    (beta : Real) (energy : ι → Real) (q : Fin 2) (i : ι) :
    gibbsProbability beta (fun qi : Fin 2 × ι => energy qi.2) (q, i) =
      (2 : Real)⁻¹ * gibbsProbability beta energy i := by sorry
