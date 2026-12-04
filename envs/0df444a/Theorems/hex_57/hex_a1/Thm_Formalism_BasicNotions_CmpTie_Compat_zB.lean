-- Prove2me | Theorems.hex_57.hex_a1.Thm_Formalism_BasicNotions_CmpTie_Compat_zB
-- name    : Formalism.BasicNotions.CmpTie.Compat.zB
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-04T14:09:47.049059+00:00
-- url     : https://prove2.me/theorems/57a16586-823b-5464-ad68-3219c93b533d
-- title:
--   Compat: z B
-- statement:
--   The Compat construction uses the z B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/ZD.lean#L33-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ThetaCorrespondence/CrystallineComparison/ZD.lean#L33-L35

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

theorem Formalism.BasicNotions.CmpTie.Compat.zB (h : Compat l eB eD eP) :
    ∀ z : ℤ_[l], eB (Per.zB l z) = Per6.zB l z := by sorry
