-- Prove2me | Theorems.hex_75.hex_f2.Thm_UpperTheory_TNZ_Grp_stepL_suppProd
-- name    : UpperTheory.TNZ.Grp.stepL_suppProd
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T13:40:49.37319+00:00
-- url     : https://prove2.me/theorems/75f2158f-b798-5e1b-9deb-be7c21460164
-- title:
--   Grp: step L supp Prod
-- statement:
--   The Grp construction uses the step L supp Prod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IwahoriTypeSupport/JacProd.lean#L398-L436
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/IwahoriTypeSupport/JacProd.lean#L398-L436

import Mathlib
import Definitions.hex_78.hex_fc.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IwahoriTypeSupport_TorusScalar
import Definitions.hex_01.hex_2d.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_JacquetFiniteLength2
import Definitions.hex_c6.hex_4e.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Tensor2
import Definitions.hex_56.hex_d6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_Subquotient2
import Definitions.hex_6d.hex_f9.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_SupportProduct
import Definitions.hex_84.hex_a8.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_IwahoriTypeSupport_JacProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped Classical
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL ValuativeRel Matrix
open UpperTheory UpperTheory.TNZ
open UpperTheory.TNZ.Grp
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
variable {n : ℕ}

theorem UpperTheory.TNZ.Grp.stepL_suppProd (G : Grp k n) : G.StepL_suppProd := by sorry
