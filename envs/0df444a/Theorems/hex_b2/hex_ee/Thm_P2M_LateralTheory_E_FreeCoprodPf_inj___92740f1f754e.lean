-- Prove2me | Theorems.hex_b2.hex_ee.Thm_P2M_LateralTheory_E_FreeCoprodPf_inj___92740f1f754e
-- name    : P2M_LateralTheory_E_FreeCoprodPf_inj___92740f1f754e
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T09:42:30.745561+00:00
-- url     : https://prove2.me/theorems/b2ee1843-43a3-50d0-a8cf-53a9f398edd3
-- title:
--   P2 M Lateral Theory E Free Coprod Pf inj   92740f1f754e: P2 M Lateral Theory E Free Coprod Pf inj   92740f1f754e
-- statement:
--   The P2 M Lateral Theory E Free Coprod Pf inj   92740f1f754e construction uses the P2 M Lateral Theory E Free Coprod Pf inj   92740f1f754e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FreeCoprodPf.lean#L33-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FreeCoprodPf.lean#L33-L33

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

theorem P2M_LateralTheory_E_FreeCoprodPf_inj___92740f1f754e (j : ι) : inj X j ≫ φ X = yoneda.map (Sigma.ι X j) := by sorry

alias «LateralTheory».«E».«FreeCoprodPf».«inj_φ» := P2M_LateralTheory_E_FreeCoprodPf_inj___92740f1f754e
