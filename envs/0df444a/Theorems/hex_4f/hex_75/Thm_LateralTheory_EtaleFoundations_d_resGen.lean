-- Prove2me | Theorems.hex_4f.hex_75.Thm_LateralTheory_EtaleFoundations_d_resGen
-- name    : LateralTheory.EtaleFoundations.d_resGen
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:53:17.705429+00:00
-- url     : https://prove2.me/theorems/4f756854-5295-4bf1-a149-d9b4030a3a8c
-- title:
--   Etale Foundations: d res Gen
-- statement:
--   The Etale Foundations construction uses the d res Gen property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/KumExistsPf.lean#L63-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/TateTwists/KumExistsPf.lean#L63-L65

import Definitions.hex_ca.hex_db.Def_Development_EtaleCohomology_TateTwists_EtaleKummerClassSpecificationOfExistenceNaturali
import Definitions.hex_e6.hex_f4.Def_Development_EtaleCohomology_TateTwists_KumExistsPf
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
variable (q : ℕ) [NeZero q]

theorem LateralTheory.EtaleFoundations.d_resGen (hR : L_res_sec) {U : Scheme.{0}} (ζ : Prim q Γ(U, ⊤)) :
    Sec.map ((res (ZMod q) (tw q 1)).d 0 1) (resGen 1 ζ) = 0 := by sorry
