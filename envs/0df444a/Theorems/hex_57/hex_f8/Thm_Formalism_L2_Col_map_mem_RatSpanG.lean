-- Prove2me | Theorems.hex_57.hex_f8.Thm_Formalism_L2_Col_map_mem_RatSpanG
-- name    : Formalism.L2.Col.map_mem_RatSpanG
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T04:39:14.153133+00:00
-- url     : https://prove2.me/theorems/57f8454b-5bbd-57a7-9562-7984e401e8f8
-- title:
--   Col: map mem Rat Span G
-- statement:
--   The Col construction uses the map mem Rat Span G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValRat.lean#L103-L152
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValRat.lean#L103-L152

import Definitions.hex_56.hex_9d.Def_Formalism_LocalToGlobal_Columns_TiedVal
import Definitions.hex_73.hex_9a.Def_Formalism_LocalToGlobal_Columns_TiedValRat
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module Matrix
open scoped TensorProduct Pointwise
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.UG Formalism.L2.Forms
variable {K : Type} [Field K] (s : K →+* ℂ) {ι : Type} [Fintype ι] {n : ℕ}
variable [CharZero K]

theorem Formalism.L2.Col.map_mem_RatSpanG (lam : ι → DomWeight n) {F : MvPolynomial (ι × Fin n × Fin n) K} (hF : F ∈ VV K lam) :
    MvPolynomial.map s F ∈ RatSpanG s lam := by sorry
