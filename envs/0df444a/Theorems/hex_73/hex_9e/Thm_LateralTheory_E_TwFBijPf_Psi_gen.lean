-- Prove2me | Theorems.hex_73.hex_9e.Thm_LateralTheory_E_TwFBijPf_Psi_gen
-- name    : LateralTheory.E.TwFBijPf.Psi_gen
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-02T09:42:11.524226+00:00
-- url     : https://prove2.me/theorems/739e708a-ac2c-5e33-b8cf-810cacf6f68e
-- title:
--   Tw FBij Pf: Psi gen
-- statement:
--   The Tw FBij Pf construction uses the Psi gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwFBijPf.lean#L125-L127
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/EtaleSheaves/TwFBijPf.lean#L125-L127

import Definitions.hex_16.hex_3c.Def_Development_EtaleCohomology_EtaleSheaves_SHEqvPf
import Definitions.hex_3f.hex_ac.Def_Development_EtaleCohomology_EtaleSheaves_TwFBijPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry GlobalTheory.EtC Polynomial IsLocalRing
open LateralTheory LateralTheory.E LateralTheory.E.TwFBijPf
variable {q : ℕ} [NeZero q] (i : ℤ) {C : Type} [CommRing C] [IsLocalRing C]

theorem LateralTheory.E.TwFBijPf.Psi_gen (η : Prim q C) : Psi i η (gen i η) = 1 := by sorry
