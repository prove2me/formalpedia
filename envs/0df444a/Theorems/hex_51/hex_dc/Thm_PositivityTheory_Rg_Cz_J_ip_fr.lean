-- Prove2me | Theorems.hex_51.hex_dc.Thm_PositivityTheory_Rg_Cz_J_ip_fr
-- name    : PositivityTheory.Rg.Cz.J.ip_fr
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T06:38:01.525584+00:00
-- url     : https://prove2.me/theorems/51dc42eb-8836-5631-850e-88bec5262ba3
-- title:
--   J: ip fr
-- statement:
--   The J construction uses the ip fr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/FrameExistence/FrameHolds.lean#L43-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/RepresentationTheoryGL/CasimirAlgebra/KugaCoordinates/FrameExistence/FrameHolds.lean#L43-L49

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

theorem PositivityTheory.Rg.Cz.J.ip_fr (X : Matrix (Fin a) (Fin a) (Cinf E)) (x : InfinitePlace E × Fin a × Fin a) :
    ip X (fr x).1 = (X x.2.2 x.2.1 x.1 * c0).re + (X x.2.1 x.2.2 x.1 * star c0).re := by sorry
