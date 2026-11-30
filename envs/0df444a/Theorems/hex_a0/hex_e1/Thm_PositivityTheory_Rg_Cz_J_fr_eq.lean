-- Prove2me | Theorems.hex_a0.hex_e1.Thm_PositivityTheory_Rg_Cz_J_fr_eq
-- name    : PositivityTheory.Rg.Cz.J.fr_eq
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T06:37:05.33581+00:00
-- url     : https://prove2.me/theorems/a0e1a66f-0273-5f62-afdf-8ae97c19226c
-- title:
--   J: fr eq
-- statement:
--   The J construction uses the fr eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/FrameExistence/FrameHolds.lean#L20-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/FrameExistence/FrameHolds.lean#L20-L27

import Definitions.hex_e7.hex_dd.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_IsStarRep
import Definitions.hex_5d.hex_7a.Def_Development_WeilBound_RepresentationTheoryGL_CasimirAlgebra_KugaCoordinates_FrameExistence_FrameHolds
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
open PositivityTheory.Rg.Cz
set_option linter.unusedSectionVars false
variable {E : Type} [Field E] [NumberField E] {a : ℕ}

theorem PositivityTheory.Rg.Cz.J.fr_eq (x : InfinitePlace E × Fin a × Fin a) :
    (fr x).1 = single x.2.1 x.2.2 (Pi.single x.1 c0 : Cinf E) + single x.2.2 x.2.1 (Pi.single x.1 (star c0) : Cinf E) := by sorry
