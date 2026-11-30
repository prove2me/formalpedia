-- Prove2me | Theorems.hex_be.hex_d4.Thm_P2M_GlobalTheory_FourthRootStd_h___9eeae9deabe9
-- name    : P2M_GlobalTheory_FourthRootStd_h___9eeae9deabe9
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:28:49.91599+00:00
-- url     : https://prove2.me/theorems/bed4bea5-f6e1-5e75-9a8e-1c1661606a8d
-- title:
--   P2 M Global Theory Fourth Root Std h   9eeae9deabe9: P2 M Global Theory Fourth Root Std h   9eeae9deabe9
-- statement:
--   The P2 M Global Theory Fourth Root Std h   9eeae9deabe9 construction uses the P2 M Global Theory Fourth Root Std h   9eeae9deabe9 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SpanRangeEmb4EqTop.lean#L582-L584
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/SpanRangeEmb4EqTop.lean#L582-L584

import Mathlib
import Definitions.hex_8b.hex_6f.Def_Formalism_LocalToGlobal_KernelLattices_LateralTheory
import Definitions.hex_19.hex_e3.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_MulVSubRight
import Definitions.hex_12.hex_e0.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PStdChar
import Definitions.hex_23.hex_a4.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PThIndep
import Definitions.hex_1e.hex_59.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_DeterminantNormOneOfUnitDisc
import Definitions.hex_05.hex_c9.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkChi
import Definitions.hex_5a.hex_b3.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_PLinkThU
import Definitions.hex_7c.hex_5b.Def_Formalism_LocalToGlobal_TorsionIntegrality_QuadraticSemicharacters_CayleyGaussianIntegrals_CayleyGaussianIntegralsCongrFact
import Definitions.hex_f3.hex_26.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_SpanRangeEmb4EqTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators ComplexConjugate
open NumberField Formalism.BasicNotions Classical
open GlobalTheory GlobalTheory.FourthRootStd
open Formalism.MainNotions Formalism.L2.Ker Formalism.L2.Th1.H Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity
open Formalism.L2.Th1.F (cmTheta)
variable {D : D7} {cc : Ideal (𝓞 D.host.K)} {δ : ℂ}
variable (B : Base D cc δ)

theorem P2M_GlobalTheory_FourthRootStd_h___9eeae9deabe9 : (1 - cmTheta 1 D.host.d) * (B.ω₀ / 2) ∉ B.L.lattice := by sorry

alias «GlobalTheory».«FourthRootStd».«hθ'» := P2M_GlobalTheory_FourthRootStd_h___9eeae9deabe9
