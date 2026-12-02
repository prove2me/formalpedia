-- Prove2me | Theorems.hex_5f.hex_d5.Thm_LateralTheory_E_ULAPf_SpS_comp
-- name    : LateralTheory.E.ULAPf.SpS.comp
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-02T09:43:37.936257+00:00
-- url     : https://prove2.me/theorems/5fd50288-5b40-5d9f-9003-fa74cafcce8d
-- title:
--   Sp S: comp
-- statement:
--   The Sp S construction uses the comp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpSOfIntegralInjective.lean#L19-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/SpSOfIntegralInjective.lean#L19-L23

import Definitions.hex_8a.hex_e6.Def_Development_EtaleCohomology_EtaleSheaves_EtaleBaseChangeFractionFieldIndEtaleOverPolynomi
import Definitions.hex_f2.hex_a6.Def_Development_EtaleCohomology_EtaleSheaves_SpSOfIntegralInjective
import Theorems.hex_26.hex_33.Thm_LateralTheory_E_t_E3Cut_RE_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC
open LateralTheory LateralTheory.E LateralTheory.E.ULAPf
open LateralTheory.E.t_E3Cut

theorem LateralTheory.E.ULAPf.SpS.comp {C D E : CommRingCat.{0}} {f : C ⟶ D} {g : D ⟶ E} (hf : SpS f) (hg : SpS g) : SpS (f ≫ g) := by sorry
