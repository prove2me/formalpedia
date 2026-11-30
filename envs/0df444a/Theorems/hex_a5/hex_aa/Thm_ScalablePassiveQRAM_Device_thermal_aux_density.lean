-- Prove2me | Theorems.hex_a5.hex_aa.Thm_ScalablePassiveQRAM_Device_thermal_aux_density
-- name    : ScalablePassiveQRAM.Device.thermal_aux_density
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T00:02:28.027613+00:00
-- url     : https://prove2.me/theorems/a5aa1193-3776-5e32-adf6-7842833f66f6
-- title:
--   The thermal auxiliary marginal is a density operator
-- statement:
--   Let $K_D$ be the physical Hamiltonian of the device (hopping terms plus on-site pinning) restricted to the sector with classical memory contents $D$, acting on the root ports $AB$ and the auxiliary (carrier and switch) qubits. For every inverse temperature $\beta\in\mathbb R$ define the Gibbs state and its auxiliary marginal
--
--   $$\Gamma_{\beta,D}=\frac{e^{-\beta K_D}}{\operatorname{tr} e^{-\beta K_D}},\qquad \rho_{\beta,D}=\operatorname{tr}_{AB}\Gamma_{\beta,D}.$$
--
--   Then $\rho_{\beta,D}$ is a density operator: it is positive semidefinite and has unit trace.
--
--   This is the well-posedness of the idle device state used in Theorem 8 (thermal initialization); it holds for every real $\beta$ because $K_D$ is Hermitian.
--
--   **Formalization Note** The statement is `IsDensityOperator (thermalAux n Ω Δ β D)`, with no hypotheses on the parameters.
-- source:
--   Siddhartha Jain, Alexander Dalzell, Connor Hann, STOC 2027 submission #129 (October 2026), §4.2, Eq. (61), p. 28

import Definitions.hex_20.hex_d7.Def_ScalablePassiveQRAM_Device_Energy
import Mathlib

open scoped BigOperators Matrix
set_option synthInstance.maxSize 10000
noncomputable section
namespace ScalablePassiveQRAM.Device
local instance thAuxDensDecidable (p : Prop) : Decidable p := Classical.propDecidable p
local instance thAuxDensDecidableEq (a : Type) : DecidableEq a := Classical.decEq a

theorem thermal_aux_density (n : ℕ) (Ω Δ β : ℝ) (D : Database n) :
    WildeQIT.IsDensityOperator (thermalAux n Ω Δ β D) := by sorry

end ScalablePassiveQRAM.Device
