-- Prove2me | Theorems.hex_70.hex_e2.Thm_LateralTheory_EtaleFoundations_isUnit_q_pull
-- name    : LateralTheory.EtaleFoundations.isUnit_q_pull
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T19:57:33.751721+00:00
-- url     : https://prove2.me/theorems/70e22bbc-9dc4-5813-ac89-e853e3335b61
-- title:
--   Etale Foundations: is Unit q pull
-- statement:
--   The Etale Foundations construction uses the is Unit q pull property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/KumPowCocPf.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/KumPowCocPf.lean#L26-L28

import Definitions.hex_b1.hex_4f.Def_Development_EtaleCohomology_TateTwists_KumAddPf
import Definitions.hex_48.hex_10.Def_Development_EtaleCohomology_TateTwists_KumPowCocPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
open LateralTheory LateralTheory.EtaleFoundations

theorem LateralTheory.EtaleFoundations.isUnit_q_pull {U X : Scheme.{0}} (q : ℕ) (x : U ⟶ X) (hq : IsUnit (q : Γ(X, ⊤))) :
    IsUnit (q : Γ(U, ⊤)) := by sorry
