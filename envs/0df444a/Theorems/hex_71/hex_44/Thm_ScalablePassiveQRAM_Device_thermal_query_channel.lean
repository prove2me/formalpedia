-- Prove2me | Theorems.hex_71.hex_44.Thm_ScalablePassiveQRAM_Device_thermal_query_channel
-- name    : ScalablePassiveQRAM.Device.thermal_query_channel
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:02:26.792326+00:00
-- url     : https://prove2.me/theorems/7144dfe2-214d-57c2-888b-52b0d98648e1
-- title:
--   One thermal QRAM query is a quantum channel
-- statement:
--   Fix the database $D$ and the parameters $\Omega,\Delta$. One physical query (Eq. (62)) acts on the logical address-bus register together with the retained auxiliary qubits by
--
--   $$\mathcal C_D(\rho)=\mathcal B_{\mathrm{out}}\bigl(e^{-iK_D\tau}\,\mathcal B_{\mathrm{in}}(\rho)\,e^{iK_D\tau}\bigr),\qquad \tau=\pi/\Omega,$$
--
--   where $\mathcal B_{\mathrm{in}}$ prepares the input root carrier in $|\star\rangle$ and loads the address and bus into the dual-rail root ports, and $\mathcal B_{\mathrm{out}}$ decodes the root ports (mapping invalid port states to the all-zero logical value) and resets the input and output root carriers to empty. Then $\mathcal C_D$ is a quantum channel: it admits a Choi–Kraus decomposition $\mathcal C_D(X)=\sum_l V_lXV_l^\dagger$ with $\sum_l V_l^\dagger V_l=I$.
--
--   This is needed to apply the hybrid argument (contractivity of the query under extension by a reference system).
--
--   **Formalization Note** Stated as the existence of a `WildeQIT.QChannel` whose `apply` agrees with `thermalQuery n Ω Δ D` on every operator.
-- source:
--   Siddhartha Jain, Alexander Dalzell, Connor Hann, STOC 2027 submission #129 (October 2026), §4.2, Eq. (62), p. 29

import Definitions.hex_20.hex_d7.Def_ScalablePassiveQRAM_Device_Energy
import Mathlib

open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device
local instance thQChanDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance thQChanDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem thermal_query_channel (n : ℕ) (Ω Δ : ℝ) (D : Database n) :
    ∃ N : WildeQIT.QChannel (Logical n × AuxBasis n) (Logical n × AuxBasis n),
      ∀ X, thermalQuery n Ω Δ D X = N.apply X := by sorry

end ScalablePassiveQRAM.Device
