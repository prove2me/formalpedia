-- Prove2me | Theorems.hex_5a.hex_d7.Thm_P2M_Formalism_BasicNotions_CmpTie_Compat___185397b8dba4
-- name    : P2M_Formalism_BasicNotions_CmpTie_Compat___185397b8dba4
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:10:18.500478+00:00
-- url     : https://prove2.me/theorems/5ad75232-6620-55cd-9b5a-3dd20cbf7bfe
-- title:
--   P2 M Formalism Basic Notions Cmp Tie Compat   185397b8dba4: P2 M Formalism Basic Notions Cmp Tie Compat   185397b8dba4
-- statement:
--   The P2 M Formalism Basic Notions Cmp Tie Compat   185397b8dba4 construction uses the P2 M Formalism Basic Notions Cmp Tie Compat   185397b8dba4 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/ZD.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/ZD.lean#L45-L47

import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_8c.hex_b8.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_LocTied6
import Definitions.hex_81.hex_4f.Def_Development_AutomorphicArithmetic_ThetaCorrespondence_CrystallineComparison_ZD
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.BasicNotions Formalism.BasicNotions.CmpTie
open Formalism.BasicNotions Formalism.BasicNotions.Loc
open scoped Formalism.Per
variable (l : ℕ) [Fact l.Prime]
variable {l} {eB : Per.Bcris l ≃+* Per6.Bcris l} {eD : Per.BdR l ≃+* Per6.BdR l} {eP : Per.BdRp l ≃+* Per6.BdRp l}

theorem P2M_Formalism_BasicNotions_CmpTie_Compat___185397b8dba4 (h : Compat l eB eD eP) :
    ∀ y : Per.BdRp l, Per6.θD l (eP y) = Per.θD l y := by sorry

alias «Formalism».«BasicNotions».«CmpTie».«Compat».«θ» := P2M_Formalism_BasicNotions_CmpTie_Compat___185397b8dba4
