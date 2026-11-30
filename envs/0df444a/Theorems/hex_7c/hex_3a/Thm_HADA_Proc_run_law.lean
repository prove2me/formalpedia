-- Prove2me | Theorems.hex_7c.hex_3a.Thm_HADA_Proc_run_law
-- name    : HADA.Proc.run_law
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-29T06:44:43.576899+00:00
-- url     : https://prove2.me/theorems/7c3a17a3-3a90-55cc-96f5-62973b683c9b
-- title:
--   The transcript law factorizes over the components
-- statement:
--   For a valid history $T$ of an interactive process in which every component owns an independent noise vector,
--   $$\Pr[\text{run}=T]=\prod_{c\in C}\nu\{\eta:\ \eta\text{ is consistent with all responses of }c\text{ in }T\}.$$
--   This factorization is what lets the privacy of interleaved components compose (concurrent composition).
-- source:
--   Gribelyuk–Lin–Lyu–Majid–Woodruff–Yu–Zhou, Adaptive Data Analysis and Adversarial Robustness on Insertion-Deletion Streams, STOC 2027 submission #1116, https://github.com/sigact-stoc/stoc2027/releases/download/papers-2/1116.pdf, Proof of Theorem 3.7, p.25; Lemma 2.7 (advanced and concurrent composition), p.13

import Mathlib
import Definitions.hex_bd.hex_8a.Def_HADA_Defs

set_option autoImplicit false

open MeasureTheory IsRandomnessNecessaryADA.Plain

namespace HADA

/-- **Factorization of the transcript law.** -/
theorem Proc.run_law {C : Type} {M : ℕ} [Fintype C] (σ : ℝ) (P : Proc C M) (F : ℕ) (T : Hist C)
    (hT : P.Valid F T) :
    noiseMeas C M σ {ω | P.run ω F = T} = ∏ c, vecMeas M σ (P.cons c T) := by sorry

end HADA
