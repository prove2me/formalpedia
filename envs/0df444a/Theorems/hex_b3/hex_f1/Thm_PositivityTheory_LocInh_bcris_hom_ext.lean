-- Prove2me | Theorems.hex_b3.hex_f1.Thm_PositivityTheory_LocInh_bcris_hom_ext
-- name    : PositivityTheory.LocInh.bcris_hom_ext
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T00:57:10.790544+00:00
-- url     : https://prove2.me/theorems/b3f1672e-87fa-5a64-8cb0-f6cf69c582d3
-- title:
--   Loc Inh: bcris hom ext
-- statement:
--   The Loc Inh construction uses the bcris hom ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/ExistsMapEqOfPowMul.lean#L171-L173
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/CrystallinePeriodRings/ExistsMapEqOfPowMul.lean#L171-L173

import Mathlib
import Definitions.hex_b8.hex_8b.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataNLoc
import Definitions.hex_09.hex_f1.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_InstCommRingBcris
import Definitions.hex_f6.hex_b9.Def_GroundTheory_PAdicHodge_BCrisPlusInvariants
import Definitions.hex_e6.hex_43.Def_Development_WeilBound_CoreStatements_CrystallinePeriodRings_ExistsMapEqOfPowMul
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
variable (l : ℕ) [Fact l.Prime]
local notation "Acris" => ACris.ACris ℂ_[l] l
variable {l}

theorem PositivityTheory.LocInh.bcris_hom_ext {E : Type} [Semiring E] {f g : Per6.Bcris l →+* E}
    (h : ∀ x, f (Per6.cB l x) = g (Per6.cB l x)) : f = g := by sorry
