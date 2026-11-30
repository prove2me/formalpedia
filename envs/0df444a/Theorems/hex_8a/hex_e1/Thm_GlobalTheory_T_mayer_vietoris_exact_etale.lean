-- Prove2me | Theorems.hex_8a.hex_e1.Thm_GlobalTheory_T_mayer_vietoris_exact_etale
-- name    : GlobalTheory.T.mayer_vietoris_exact_etale
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-30T01:28:21.010007+00:00
-- url     : https://prove2.me/theorems/8ae12feb-c83d-5715-a003-3012be143870
-- title:
--   T: mayer vietoris exact etale
-- statement:
--   The T construction uses the mayer vietoris exact etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MayerVietorisExactEtaleStatement.lean#L8-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MayerVietorisExactEtaleStatement.lean#L8-L9

import Mathlib
import Definitions.hex_ac.hex_9e.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MayerVietorisExactEtale
import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_89.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AwayHomCompAlgebraMap
import Definitions.hex_1e.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MayerVietorisExactEtaleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC GlobalTheory.AffineCurveNbhd
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.mayer_vietoris_exact_etale : ∀ (q : ℕ) (A A' : Type) [CommRing A] [CommRing A'] [Algebra A A'] [Algebra.Etale A A'] (f : A), IsNbhd A A' f → ∀ n i : ℤ, ∃ δ : Ht q (sp (Localization.Away (algebraMap A A' f))) n i →+ Ht q (sp A) (n + 1) i, Function.Exact δ (fun x : Ht q (sp A) (n + 1) i => (pull _ (spMap (algebraMap A (Localization.Away f))) _ _ x, pull _ (spMap (algebraMap A A')) _ _ x)) ∧ ∀ (A'' : Type) [CommRing A''] [Algebra A A''] [Algebra.Etale A A''] (φ : A' →ₐ[A] A''), IsNbhd A A'' f → ∀ z, pull _ (spMap (awayHom φ f)) _ _ z = 0 → δ z = 0 := by sorry
