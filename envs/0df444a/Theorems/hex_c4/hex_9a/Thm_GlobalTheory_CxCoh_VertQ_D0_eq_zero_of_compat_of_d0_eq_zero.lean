-- Prove2me | Theorems.hex_c4.hex_9a.Thm_GlobalTheory_CxCoh_VertQ_D0_eq_zero_of_compat_of_d0_eq_zero
-- name    : GlobalTheory.CxCoh.VertQ.D0_eq_zero_of_compat_of_d0_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T22:41:10.526378+00:00
-- url     : https://prove2.me/theorems/c49a868d-dd47-5d47-ab04-eb2ad45d9b14
-- title:
--   Vert Q: D0 eq zero of compat of d0 eq zero
-- statement:
--   The Vert Q construction uses the D0 eq zero of compat of d0 eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalH0BijectiveH1InjectiveUniverses.lean#L24-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalH0BijectiveH1InjectiveUniverses.lean#L24-L27

import Mathlib
import Definitions.hex_5f.hex_e2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_PullbackBijectiveDegreesOneTwo
import Definitions.hex_07.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_VerticalH0BijectiveH1InjectiveUniverses
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory GlobalTheory.CxCoh
open GlobalTheory GlobalTheory.CxCoh GlobalTheory.CxCoh.VertQ
universe a b

theorem GlobalTheory.CxCoh.VertQ.D0_eq_zero_of_compat_of_d0_eq_zero {C' : Type b} [Category.{0} C'] (L : Cx C') (g : L.M0.c0)
    (h1 : ∀ T T' (φ : T ⟶ T'), g T' - L.M0.map φ (g T) = 0) (h2 : ∀ T, L.d0 T (g T) = 0) :
    L.D0 g = 0 := by sorry
