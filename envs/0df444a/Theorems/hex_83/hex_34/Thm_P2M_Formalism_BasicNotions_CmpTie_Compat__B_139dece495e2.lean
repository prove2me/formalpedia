-- Prove2me | Theorems.hex_83.hex_34.Thm_P2M_Formalism_BasicNotions_CmpTie_Compat__B_139dece495e2
-- name    : P2M_Formalism_BasicNotions_CmpTie_Compat__B_139dece495e2
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:10:18.250759+00:00
-- url     : https://prove2.me/theorems/8334378a-e44c-5a4a-9f98-a55220d5405b
-- title:
--   P2 M Formalism Basic Notions Cmp Tie Compat  B 139dece495e2: P2 M Formalism Basic Notions Cmp Tie Compat  B 139dece495e2
-- statement:
--   The P2 M Formalism Basic Notions Cmp Tie Compat  B 139dece495e2 construction uses the P2 M Formalism Basic Notions Cmp Tie Compat  B 139dece495e2 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/ZD.lean#L57-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/ZD.lean#L57-L59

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

theorem P2M_Formalism_BasicNotions_CmpTie_Compat__B_139dece495e2 (h : Compat l eB eD eP) :
    ∀ b : Per.Bcris l, eB (Per.φB l b) = Per6.φB l (eB b) := by sorry

alias «Formalism».«BasicNotions».«CmpTie».«Compat».«φB» := P2M_Formalism_BasicNotions_CmpTie_Compat__B_139dece495e2
