-- Prove2me | Theorems.hex_d2.hex_a8.Thm_Formalism_L2_Col_tieLev_isLevOf
-- name    : Formalism.L2.Col.tieLev_isLevOf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-08T05:43:49.023477+00:00
-- url     : https://prove2.me/theorems/d2a8a056-b736-5a5c-b722-30dea63686d3
-- title:
--   Col: tie Lev is Lev Of
-- statement:
--   The Col construction uses the tie Lev is Lev Of property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValFi.lean#L265-L266
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValFi.lean#L265-L266

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_8c.hex_ea.Def_Formalism_LocalToGlobal_Columns_TiedValFi
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
variable {X : Fields} {Pr : Primes X} {R : Ranks} (W : Wts X Pr.Word R) (Λ : ∀ j, LevFam X.E X.K (R.N j) Pr.vGs)
  (hc : CMData X.F X.E) (hX : X.Ok) (hPr : Pr.Ok) (σ₀ : X.K →+* ℂ) (hσ : ∀ x : X.K, σ₀ (star x) = starRingEnd ℂ (σ₀ x))
  (u : Pr.Word) (i : ℕ) (c₀ : DiaG X.E (Pr.vT u)) (hS : DecoPtSurj hc (R.N i) (Pr.vT u) Pr.vGs)

theorem Formalism.L2.Col.tieLev_isLevOf {n : ℕ} [NeZero n] (Λ' : LevFam X.E X.K n Pr.vGs) :
    IsLevOf hc σ₀ Λ' (tieLev hc hX hPr σ₀ u Λ') (ST := Pr.vT u) := by sorry
