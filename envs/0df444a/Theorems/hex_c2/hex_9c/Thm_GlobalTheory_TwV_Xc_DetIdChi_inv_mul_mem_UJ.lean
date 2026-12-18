-- Prove2me | Theorems.hex_c2.hex_9c.Thm_GlobalTheory_TwV_Xc_DetIdChi_inv_mul_mem_UJ
-- name    : GlobalTheory.TwV.Xc.DetIdChi.inv_mul_mem_UJ
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-17T23:26:13.177897+00:00
-- url     : https://prove2.me/theorems/c29c0e8b-b489-53f0-9fcc-370d9fbd6ecf
-- title:
--   Det Id Chi: inv mul mem UJ
-- statement:
--   The Det Id Chi construction uses the inv mul mem UJ property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelLatticeDetIdealCharacterEqConstMulDet.lean#L33-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/KernelLatticeDetIdealCharacterEqConstMulDet.lean#L33-L47

import Mathlib
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_78.hex_49.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StepCoordsConjUnitaryAndCarriesCompanionStatement
import Definitions.hex_fd.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParametersCharOnNormOneIdelesMulUnramifiedClassValueStatement
import Definitions.hex_c2.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ToMatrixCoMulSymm
import Definitions.hex_ab.hex_41.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_DetUnitaryAdelicPointGramStepNormOne
import Definitions.hex_56.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_KernelLatticeDetIdealCharacterEqConstMulDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField IsDedekindDomain Formalism.MainNotions Formalism.MainNotions.G Formalism.MainNotions.FormalGroupSystem Formalism.MainNotions.G.KAat Formalism.MainNotions.G.CmpJ Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.L2.DIV Formalism.UG Formalism.L2.Ker Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.L2.KerInert GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Xc GlobalTheory.TwV.Xc.DetIdChi
open Matrix

theorem GlobalTheory.TwV.Xc.DetIdChi.inv_mul_mem_UJ {E : Type} [Field E] [StarRing E] (σ : E →+* E) (hσ : ∀ x, σ x = star x) {N : ℕ} (G : Matrix (Fin N) (Fin N) E)
    (crd co : GL (Fin N) E) (h1 : cT σ crd.1 * crd.1 = G) (h2 : star co.1 * co.1 = G) : crd⁻¹ * co ∈ UJ σ G := by sorry
