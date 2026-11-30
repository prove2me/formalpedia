-- Prove2me | Theorems.hex_ae.hex_2a.Thm_GlobalTheory_CxCoh_VertQ_components_of_D0_eq_zero
-- name    : GlobalTheory.CxCoh.VertQ.components_of_D0_eq_zero
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T13:25:51.527712+00:00
-- url     : https://prove2.me/theorems/ae2ae622-a4a9-535b-9e30-13d6939b56bd
-- title:
--   Vert Q: components of D0 eq zero
-- statement:
--   The Vert Q construction uses the components of D0 eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalH0BijectiveH1InjectiveUniverses.lean#L20-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/VerticalH0BijectiveH1InjectiveUniverses.lean#L20-L22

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

theorem GlobalTheory.CxCoh.VertQ.components_of_D0_eq_zero {C' : Type b} [Category.{0} C'] (L : Cx C') (g : L.M0.c0) (h : L.D0 g = 0) :
    (∀ T T' (φ : T ⟶ T'), g T' - L.M0.map φ (g T) = 0) ∧ ∀ T, L.d0 T (g T) = 0 := by sorry
