-- Prove2me | Theorems.hex_c4.hex_6b.Thm_OracleDistill_lemma_45
-- name    : OracleDistill.lemma_45
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T11:56:01.443764+00:00
-- url     : https://prove2.me/theorems/c46beeee-12ba-5436-a437-42254dd68ed7
-- title:
--   Lemma 45 — pth(γ,0) → 3/4 as γ → 1
-- statement:
--   (Distillation threshold at zero precision exponent; arXiv:2609.31596v1, Lemma 45, p. 94). The distillation threshold (34) at `ν = 0` satisfies `p_th(γ, 0) → 3/4` as `γ → 1`.
--
--   Differences from the source: none.
-- source:
--   R. Shen and S. Choi, Oracle Distillation, arXiv:2609.31596v1, Lemma 45, p. 94

import Mathlib
import Definitions.hex_84.hex_4d.Def_OracleDistill_Entropy

open Matrix Filter Topology
open scoped Kronecker ComplexOrder

namespace OracleDistill

attribute [local instance] Classical.propDecidable

/-- **Lemma 45** (Distillation threshold at zero precision exponent; arXiv:2609.31596v1, Lemma 45,
p. 94). The distillation threshold (34) at `ν = 0` satisfies `p_th(γ, 0) → 3/4` as `γ → 1`. -/
theorem lemma_45 : Tendsto (fun γ => pth γ 0) (𝓝[<] 1) (𝓝 (3 / 4)) := by sorry

end OracleDistill
