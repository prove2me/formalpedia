-- Prove2me | Theorems.hex_9a.hex_de.Thm_GlobalTheory_T_charOnNormOneIdeles_mul_unramified_classValue
-- name    : GlobalTheory.T.charOnNormOneIdeles_mul_unramified_classValue
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T23:13:20.372155+00:00
-- url     : https://prove2.me/theorems/9ade6a0a-ed6f-513a-bcdd-802460346f91
-- title:
--   T: char On Norm One Ideles mul unramified class Value
-- statement:
--   The T construction uses the char On Norm One Ideles mul unramified class Value property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ParametersCharOnNormOneIdelesMulUnramifiedClassValueStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ParametersCharOnNormOneIdelesMulUnramifiedClassValueStatement.lean#L7-L8

import Mathlib
import Definitions.hex_d8.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_CharOnNormOneIdelesMulUnramifiedClassValue
import Definitions.hex_80.hex_1c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_IsUnifAt
import Definitions.hex_fd.hex_59.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ParametersCharOnNormOneIdelesMulUnramifiedClassValueStatement
import Theorems.hex_49.hex_4a.Thm_GlobalTheory_Published_HasseNorm_cm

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.charOnNormOneIdeles_mul_unramified_classValue : Sites (fun {D L hT Gi Gl Kc Dx cX ex u μ w hg Lv I H X} [Fact (D.what₂.places.resChar w).Prime] {std t J} S => (∀ x ∈ U1 (sigD D), ∀ y ∈ U1 (sigD D), chiI J (x * y) = chiI J x * chiI J y) ∧ (∀ x ∈ U1 (sigD D), x ∈ intU D.host.F D.host.E → chiI J x = 1) ∧ (∀ y : Formalism.L2.Herm.unitaryOneFiniteAdeles D.sp.cm, chiI J (Matrix.GeneralLinearGroup.det y.1) = ((D.chiD (J.dtU y) : ℂˣ) : ℂ)) ∧ ∀ x ∈ U1 (sigD D), ∃ 𝔞, TaylorLogMetric.N1 D 𝔞 ∧ chiI J x = t.χ 𝔞) := by sorry
