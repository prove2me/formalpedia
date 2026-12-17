-- Prove2me | Theorems.hex_bf.hex_0e.Thm_GlobalTheory_T_adelicDatum_invariance_support_kernelChain
-- name    : GlobalTheory.T.adelicDatum_invariance_support_kernelChain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T12:21:55.529752+00:00
-- url     : https://prove2.me/theorems/bf0e6c95-05eb-5643-9375-13a925050c46
-- title:
--   T: adelic Datum invariance support kernel Chain
-- statement:
--   The T construction uses the adelic Datum invariance support kernel Chain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicDatumInvarianceSupportKernelChainStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/AdelicDatumInvarianceSupportKernelChainStatement.lean#L6-L7

import Mathlib
import Definitions.hex_85.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicDatumInvarianceSupportKernelChain
import Definitions.hex_e8.hex_53.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_UnderTie
import Definitions.hex_38.hex_66.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AdelicDatumInvarianceSupportKernelChainStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.Ker Formalism.L2.DIV GlobalTheory.TwU GlobalTheory.TwV
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.adelicDatum_invariance_support_kernelChain : UnderTie (fun {D L hT Gi Gl Kc Y cX ex t u μ St} A dtU a => PtEx A a → SizeLaw A a) := by sorry
