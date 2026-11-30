-- Prove2me | Theorems.hex_7a.hex_a5.Thm_PositivityTheory_Rg_Cz_J_isCompact_unitaryGroup
-- name    : PositivityTheory.Rg.Cz.J.isCompact_unitaryGroup
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:51:31.185261+00:00
-- url     : https://prove2.me/theorems/7aa59f27-dbd8-4f58-a2f4-fb2a2ef359c9
-- title:
--   J: is Compact unitary Group
-- statement:
--   The J construction uses the is Compact unitary Group property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/CompactUnitaryGroups/IsCompactUnitaryGroup.lean#L52-L77
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/CompactUnitaryGroups/IsCompactUnitaryGroup.lean#L52-L77

import Definitions.hex_be.hex_ab.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_TensorRelationsGL_ClozelCohomologicalOf
import Definitions.hex_ed.hex_05.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_CompactUnitaryGroups_IsCompactUnitaryGroup
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField Matrix GlobalTheory.CuspRep GlobalTheory.GKCoh GlobalTheory.WigAlg Formalism.REAL
open scoped Classical
open PositivityTheory PositivityTheory.Rg PositivityTheory.Rg.Cz PositivityTheory.Rg.Cz.J

theorem PositivityTheory.Rg.Cz.J.isCompact_unitaryGroup (E : Type) [Field E] (a : ℕ) :
    IsCompact (Matrix.unitaryGroup (Fin a) (Cinf E) : Set (Matrix (Fin a) (Fin a) (Cinf E))) := by sorry
