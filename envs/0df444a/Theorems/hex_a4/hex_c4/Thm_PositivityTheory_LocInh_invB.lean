-- Prove2me | Theorems.hex_a4.hex_c4.Thm_PositivityTheory_LocInh_invB
-- name    : PositivityTheory.LocInh.invB
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:37:05.255488+00:00
-- url     : https://prove2.me/theorems/a4c44f72-7066-52d6-8085-5b5844e0b71c
-- title:
--   Loc Inh: inv B
-- statement:
--   The Loc Inh construction uses the inv B property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/InvRestrictScalarsMem.lean#L138-L142
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/InvRestrictScalarsMem.lean#L138-L142

import Mathlib
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
import Definitions.hex_f8.hex_16.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_PhiGalCris
import Definitions.hex_ee.hex_51.Def_GroundTheory_PAdicHodge_GalSmulAlgebraMapPadicPlus
import Definitions.hex_91.hex_1b.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InvRestrictScalarsMem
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
open GroundTheory.PAdicHodge Formalism Formalism.BasicNotions Formalism.BasicNotions.Loc
variable {l : ℕ} [Fact l.Prime]

theorem PositivityTheory.LocInh.invB (K : FinExt l) (b : Per6.Bcris l) (hb : ∀ g ∈ GK K, Per6.σB g b = b) :
    ∃ c : ↥(MaximalUnramifiedExtension l), (c : Om l) ∈ K.1 ∧ uB l c = b := by sorry
