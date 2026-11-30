-- Prove2me | Theorems.hex_d5.hex_63.Thm_GlobalTheory_T_alexanderWhitney_cup_leibniz_etale
-- name    : GlobalTheory.T.alexanderWhitney_cup_leibniz_etale
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:46:10.93995+00:00
-- url     : https://prove2.me/theorems/d563f641-0ff3-52c2-abe3-f3b2f5d9d45e
-- title:
--   T: alexander Whitney cup leibniz etale
-- statement:
--   The T construction uses the alexander Whitney cup leibniz etale property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlexanderWhitneyCupLeibnizEtaleStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/AlexanderWhitneyCupLeibnizEtaleStatement.lean#L6-L7

import Mathlib
import Definitions.hex_3e.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlexanderWhitneyCupLeibnizEtale
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_81.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AlexanderWhitneyCupLeibnizEtaleStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC

theorem GlobalTheory.T.alexanderWhitney_cup_leibniz_etale : ∀ (R : Type) [CommRing R] {I J K : Cx R} (μ : Pair I J K) {E : Spc} {n m k : ℤ} (hk : n + m = k) (α : Cochain ((chains R).obj E) I n) (β : Cochain ((chains R).obj E) J m) (γ : Cochain ((chains R).obj E) K k) (γ₁ γ₂ : Cochain ((chains R).obj E) K (k + 1)), μ.IsAW hk α β γ → μ.IsAW (by omega) (δ n (n + 1) α) β γ₁ → μ.IsAW (by omega) α (δ m (m + 1) β) γ₂ → δ k (k + 1) γ = γ₁ + n.negOnePow • γ₂ := by sorry
