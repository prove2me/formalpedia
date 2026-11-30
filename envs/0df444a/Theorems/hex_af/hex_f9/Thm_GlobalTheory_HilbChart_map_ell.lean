-- Prove2me | Theorems.hex_af.hex_f9.Thm_GlobalTheory_HilbChart_map_ell
-- name    : GlobalTheory.HilbChart.map_ell
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-27T12:17:21.621025+00:00
-- url     : https://prove2.me/theorems/aff9d57e-7d12-4edd-9b2f-ee90df42ef1d
-- title:
--   Hilb Chart: map ell
-- statement:
--   The Hilb Chart construction uses the map ell property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChartOfQuotient.lean#L139-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsChartOfQuotient.lean#L139-L141

import Mathlib
import Definitions.hex_88.hex_c5.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsChartOfQuotient
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct
open GlobalTheory GlobalTheory.HilbChart
variable {A B : Type} [CommRing A] [CommRing B] [Algebra A B] {N r : ℕ}
  (e : Module.Basis (Fin N) A B) (σ : Fin r ↪ Fin N) {S : Type} [CommRing S] [Algebra A S]
variable {S' : Type} [CommRing S'] [Algebra A S']

theorem GlobalTheory.HilbChart.map_ell (φ : S →ₐ[A] S') (c : Fin N → Fin r → S) (m : Fin N) :
    Algebra.TensorProduct.map φ (AlgHom.id A B) (ell e σ c m) = ell e σ (fun m k => φ (c m k)) m := by sorry
