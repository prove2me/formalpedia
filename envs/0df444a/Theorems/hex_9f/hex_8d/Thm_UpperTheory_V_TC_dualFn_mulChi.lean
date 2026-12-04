-- Prove2me | Theorems.hex_9f.hex_8d.Thm_UpperTheory_V_TC_dualFn_mulChi
-- name    : UpperTheory.V.TC.dualFn_mulChi
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T16:19:36.27438+00:00
-- url     : https://prove2.me/theorems/9f8d0868-0e6d-5f89-b0a0-f0426036cd50
-- title:
--   TC: dual Fn mul Chi
-- statement:
--   The TC construction uses the dual Fn mul Chi property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RDualC.lean#L159-L160
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/RDualC.lean#L159-L160

import Mathlib
import Definitions.hex_4e.hex_a4.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RInv2
import Definitions.hex_b7.hex_e2.Def_Formalism_FlagUnipotentLattices_MinkowskiFactorialBounds_AntisymmetrizedProductEqFactorialSmulQdet
import Definitions.hex_a3.hex_76.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_RDualC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Topology Matrix MeasureTheory Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR GlobalTheory.CuspRep Formalism.L2.Host
open GlobalTheory.ContraPair (barK invTOp Paired)
open scoped ContDiff
open UpperTheory UpperTheory.V UpperTheory.V.TC
open InvT
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E] {a : ℕ}

theorem UpperTheory.V.TC.dualFn_mulChi (χ : HChar E) (φ : Sm E a) : dualFn E a (mulChi a χ φ) = mulChi a χ⁻¹ (dualFn E a φ) := by sorry
