-- Prove2me | Theorems.hex_a3.hex_59.Thm_P2M_PositivityTheory_LocInh_tiedA___injective_8ad67b1cee9d
-- name    : P2M_PositivityTheory_LocInh_tiedA___injective_8ad67b1cee9d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:30:09.869436+00:00
-- url     : https://prove2.me/theorems/a35922ec-2107-5456-8ccf-fe5badb60bea
-- title:
--   P2 M Positivity Theory Loc Inh tied A   injective 8ad67b1cee9d: P2 M Positivity Theory Loc Inh tied A   injective 8ad67b1cee9d
-- statement:
--   The P2 M Positivity Theory Loc Inh tied A   injective 8ad67b1cee9d construction uses the P2 M Positivity Theory Loc Inh tied A   injective 8ad67b1cee9d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/TiedAInvOfTheta.lean#L41-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/TiedAInvOfTheta.lean#L41-L42

import Mathlib
import Definitions.hex_5e.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocalSituation
import Definitions.hex_5c.hex_d0.Def_Formalism_SharpRestriction_LevelLetterCocycles_LocCoh
import Definitions.hex_8b.hex_2e.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_NonemptyThetaLOfTied
import Definitions.hex_cc.hex_fa.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_FilQuot
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
import Definitions.hex_b2.hex_7f.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_TiedAInvOfTheta
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.LocInh
open Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations Formalism.MainNotions.N TensorProduct
open scoped Formalism.Per6
open GroundTheory.PAdicHodge
variable {l : ℕ} [Fact l.Prime]
variable {P : LocPrime l} {AI : LocAinf l P}

theorem P2M_PositivityTheory_LocInh_tiedA___injective_8ad67b1cee9d (P : LocPrime l) : Function.Injective P.ιB := by sorry

alias «PositivityTheory».«LocInh».«tiedA_ι_injective» := P2M_PositivityTheory_LocInh_tiedA___injective_8ad67b1cee9d
