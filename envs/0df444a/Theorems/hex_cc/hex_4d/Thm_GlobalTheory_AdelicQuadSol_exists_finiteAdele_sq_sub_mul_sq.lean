-- Prove2me | Theorems.hex_cc.hex_4d.Thm_GlobalTheory_AdelicQuadSol_exists_finiteAdele_sq_sub_mul_sq
-- name    : GlobalTheory.AdelicQuadSol.exists_finiteAdele_sq_sub_mul_sq
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-27T12:52:48.180941+00:00
-- url     : https://prove2.me/theorems/cc4d4c56-85ab-4d08-b47b-0bc698c23266
-- title:
--   Adelic Quad Sol: exists finite Adele sq sub mul sq
-- statement:
--   The Adelic Quad Sol construction uses the exists finite Adele sq sub mul sq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteAdeleSqSubMulSq.lean#L100-L131
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteAdeleSqSubMulSq.lean#L100-L131

import Mathlib
import Definitions.hex_0b.hex_ae.Def_GroundTheory_GlobalFields_LocalAtPlace
import Definitions.hex_aa.hex_df.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_FiniteResidueFieldAdicCompletionIntegers
import Definitions.hex_16.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteAdeleSqSubMulSq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain IsDedekindDomain.HeightOneSpectrum IsLocalRing Polynomial
open GlobalTheory GlobalTheory.AdelicQuadSol

theorem GlobalTheory.AdelicQuadSol.exists_finiteAdele_sq_sub_mul_sq : ∀ (K : Type) [Field K] [NumberField K] (δ a : K), δ ≠ 0 → a ≠ 0 → (∀ v : HeightOneSpectrum (𝓞 K), ∃ x y : v.adicCompletion K, x ^ 2 - algebraMap K (v.adicCompletion K) δ * y ^ 2 = algebraMap K (v.adicCompletion K) a) → ∃ x y : FiniteAdeleRing (𝓞 K) K, x ^ 2 - algebraMap K (FiniteAdeleRing (𝓞 K) K) δ * y ^ 2 = algebraMap K (FiniteAdeleRing (𝓞 K) K) a := by sorry
