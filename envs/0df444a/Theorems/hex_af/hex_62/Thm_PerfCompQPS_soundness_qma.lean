-- Prove2me | Theorems.hex_af.hex_62.Thm_PerfCompQPS_soundness_qma
-- name    : PerfCompQPS.soundness_qma
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-08T05:32:04.27814+00:00
-- url     : https://prove2.me/theorems/af6205ff-bdcb-5e69-89e8-5a3073c301ac
-- title:
--   Soundness 1 − 2^{−16} for QMA^𝒢: QMA^𝒢[3/4, 1/4] ⊆ QMA^𝒢[1, 1 − 2^{−16}]
-- statement:
--   Over $\mathcal G=\{H,X,\mathrm{Toffoli},S\}$: $\mathrm{QMA}_{\mathcal G}(3/4,1/4)\subseteq\mathrm{QMA}_{\mathcal G}(1,1-2^{-16})$.
--
--   Differences from the source: none.
-- source:
--   Liu and Vidick, arXiv:2609.15926v3, Soundness 1 − 2^−16 for QMA^G (Section 1.1, PDF 3), p. 3

import Definitions.hex_f9.hex_f4.Def_PerfCompQPS_Gates

open Matrix

namespace PerfCompQPS

open QMAPerfectCompleteness.Main

/-- Section 1.1 (p. 3): from completeness `3/4` and soundness `1/4` over `𝒢`, a `QMA^𝒢₁` proof system
with soundness at most `1 − 2^{−16}`. -/
theorem soundness_qma : QMAClass Gq (3 / 4) (1 / 4) ⊆ QMAClass Gq 1 (1 - 1 / 2 ^ 16) := by sorry

end PerfCompQPS
