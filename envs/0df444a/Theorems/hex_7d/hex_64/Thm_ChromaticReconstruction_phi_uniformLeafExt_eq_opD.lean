-- Prove2me | Theorems.hex_7d.hex_64.Thm_ChromaticReconstruction_phi_uniformLeafExt_eq_opD
-- name    : ChromaticReconstruction.phi_uniformLeafExt_eq_opD
-- status  : Proved
-- author  : @marwahaha
-- created : 2026-11-24T11:33:53.398056+00:00
-- url     : https://prove2.me/theorems/7d64e535-5109-4fc0-9fbb-5fffec986703
-- title:
--   Chromatic Reconstruction: phi uniform Leaf Ext eq op D
-- statement:
--   `Φ_{C_q(G)} = (-1)^{(q-1)t-1} (q-1) 𝒟_q X_G`.
--
--   Source: https://github.com/sawan201/First-Derivative-CSF-Reconstruction-for-Proper-Trees/blob/2827a80aba46196bb8a2a25760df548bef0f3e6d/RequestProject/Uniform.lean#L111-L119
-- source:
--   https://github.com/sawan201/First-Derivative-CSF-Reconstruction-for-Proper-Trees/blob/2827a80aba46196bb8a2a25760df548bef0f3e6d/RequestProject/Uniform.lean#L111-L119

import Definitions.hex_c2.hex_c4.Def_RequestProject_LeafExtMaster
import Definitions.hex_ba.hex_e4.Def_RequestProject_CompStructure
import Definitions.hex_ba.hex_3a.Def_RequestProject_Uniform
set_option autoImplicit true
open MvPolynomial Finset
open scoped Classical
noncomputable section
open ChromaticReconstruction
variable {V : Type*} [Fintype V]

theorem ChromaticReconstruction.phi_uniformLeafExt_eq_opD (q N : ℕ) (hq : 2 ≤ q) (G : SimpleGraph V)
    (hN : Fintype.card V < N) :
    phi (uniformLeafExt q G) =
      ((-1) ^ ((q - 1) * Fintype.card V - 1) * ((q - 1 : ℕ) : ℚ)) • opD q N (chromSymm G) := by sorry
