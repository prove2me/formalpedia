-- Prove2me | Theorems.hex_90.hex_0d.Thm_UpperTheory_V_ZK_Cl_diag_apply
-- name    : UpperTheory.V.ZK.Cl.diag_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:43:08.895135+00:00
-- url     : https://prove2.me/theorems/900dac45-1c3f-5636-99d7-82a14331a316
-- title:
--   Cl: diag apply
-- statement:
--   The Cl construction uses the diag apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/LatticeBlockClasses/DiagApply.lean#L36-L36
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/LatticeBlockClasses/DiagApply.lean#L36-L36

import Definitions.hex_e1.hex_f1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LemmaKOfSteps
import Definitions.hex_40.hex_8a.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_LatticeBlockClasses_DiagApply
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Polynomial
open UpperTheory UpperTheory.V UpperTheory.V.ZK UpperTheory.V.ZK.Cl
variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F] {J : Type}

theorem UpperTheory.V.ZK.Cl.diag_apply (u : J → Fˣ) (x : J → F) (j : J) : diag L u x j = (u j : F) * x j := by sorry
