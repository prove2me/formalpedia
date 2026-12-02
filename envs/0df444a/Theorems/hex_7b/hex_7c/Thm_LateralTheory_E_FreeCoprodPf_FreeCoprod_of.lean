-- Prove2me | Theorems.hex_7b.hex_7c.Thm_LateralTheory_E_FreeCoprodPf_FreeCoprod_of
-- name    : LateralTheory.E.FreeCoprodPf.FreeCoprod_of
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-02T09:42:21.673054+00:00
-- url     : https://prove2.me/theorems/7b7c6636-8354-5ae0-a282-db4919765bb6
-- title:
--   Free Coprod Pf: Free Coprod of
-- statement:
--   The Free Coprod Pf construction uses the Free Coprod of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FreeCoprodPf.lean#L78-L84
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FreeCoprodPf.lean#L78-L84

import Definitions.hex_c1.hex_68.Def_Development_EtaleCohomology_EtaleSheaves_CoprodPf
import Definitions.hex_4e.hex_0c.Def_Development_EtaleCohomology_EtaleSheaves_FreeCoprodPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC Opposite
open LateralTheory LateralTheory.E LateralTheory.E.FreeCoprodPf
variable {ι : Type} (X : ι → Scheme.{0})
variable (R : Type) [CommRing R]

theorem LateralTheory.E.FreeCoprodPf.FreeCoprod_of : LateralTheory.E.CoprodPf.FreeCoprod := by sorry
