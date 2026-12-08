-- Prove2me | Theorems.hex_68.hex_15.Thm_Formalism_L2_Col_smul_mem_RatSpanG
-- name    : Formalism.L2.Col.smul_mem_RatSpanG
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T04:39:29.205478+00:00
-- url     : https://prove2.me/theorems/68150011-e08a-5290-b7d2-4e5cc27c8207
-- title:
--   Col: smul mem Rat Span G
-- statement:
--   The Col construction uses the smul mem Rat Span G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValRat.lean#L60-L70
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/TiedValRat.lean#L60-L70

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

theorem Formalism.L2.Col.smul_mem_RatSpanG (lam : ι → DomWeight n) (r : K) {p : MvPolynomial (ι × Fin n × Fin n) ℂ}
    (hp : p ∈ RatSpanG s lam) : s r • p ∈ RatSpanG s lam := by sorry
