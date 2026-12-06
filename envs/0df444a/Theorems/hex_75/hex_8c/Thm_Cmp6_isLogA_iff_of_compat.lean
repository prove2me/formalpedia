-- Prove2me | Theorems.hex_75.hex_8c.Thm_Cmp6_isLogA_iff_of_compat
-- name    : Cmp6.isLogA_iff_of_compat
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T04:08:49.714616+00:00
-- url     : https://prove2.me/theorems/758c7ec3-a945-5c47-8529-3dfa0f981805
-- title:
--   Cmp6: is Log A iff of compat
-- statement:
--   The Cmp6 construction uses the is Log A iff of compat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/RationalRingEquivalences/IsLogCore.lean#L27-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/PeriodRingComparison/RationalRingEquivalences/IsLogCore.lean#L27-L34

import Mathlib
import Definitions.hex_0b.hex_fd.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_CrystallinePeriodRings_AcrisNAlgebraMapAinf
import Definitions.hex_85.hex_d8.Def_Development_WeilBound_CoreStatements_PeriodRingComparison_RationalRingEquivalences_IsLogCore
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GroundTheory.PAdicHodge
open Cmp6
variable (l : ℕ) [Fact l.Prime]

theorem Cmp6.isLogA_iff_of_compat (c : Reformulated.AutPerF.BdRPlus l (OC l) ≃+* Formalism.Per6.BdRp l)
    (ha : ∀ a : Reformulated.AutPerF.Ainf l (OC l), c (algebraMap _ _ a) = Formalism.Per6.aD l a)
    (hθ : ∀ y, Formalism.Per6.θD l (c y) = Reformulated.AutPerF.BdRPlus.thetaC l (PadicComplexInt l) y)
    (ε : PreTilt ↥(PadicComplexInt l) l) (y : Reformulated.AutPerF.BdRPlus l (OC l)) :
    IsLogA l ε y ↔ Formalism.Per6.IsLog l ε (c y) := by sorry
