-- Prove2me | Theorems.hex_c9.hex_59.Thm_P2M_LateralTheory_E_FreeCoprodPf_isIso_free___7445e4f2adad
-- name    : P2M_LateralTheory_E_FreeCoprodPf_isIso_free___7445e4f2adad
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-02T09:42:41.05355+00:00
-- url     : https://prove2.me/theorems/c959dfad-0a8a-5ea1-8f3c-1841e123051b
-- title:
--   P2 M Lateral Theory E Free Coprod Pf is Iso free   7445e4f2adad: P2 M Lateral Theory E Free Coprod Pf is Iso free   7445e4f2adad
-- statement:
--   The P2 M Lateral Theory E Free Coprod Pf is Iso free   7445e4f2adad construction uses the P2 M Lateral Theory E Free Coprod Pf is Iso free   7445e4f2adad property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FreeCoprodPf.lean#L72-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/FreeCoprodPf.lean#L72-L76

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

theorem P2M_LateralTheory_E_FreeCoprodPf_isIso_free___7445e4f2adad : IsIso ((free R).map (φ X)) := by sorry

alias «LateralTheory».«E».«FreeCoprodPf».«isIso_free_φ» := P2M_LateralTheory_E_FreeCoprodPf_isIso_free___7445e4f2adad
