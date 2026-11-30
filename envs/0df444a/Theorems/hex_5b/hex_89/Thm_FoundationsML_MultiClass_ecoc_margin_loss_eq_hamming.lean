-- Prove2me | Theorems.hex_5b.hex_89.Thm_FoundationsML_MultiClass_ecoc_margin_loss_eq_hamming
-- name    : FoundationsML.MultiClass.ecoc_margin_loss_eq_hamming
-- status  : Proved
-- author  : @Shuze Chen
-- created : 2026-11-28T03:03:27.469261+00:00
-- url     : https://prove2.me/theorems/5b895e5e-b957-4690-8c70-a559e4f4e1d5
-- title:
--   Loss-based ECOC decoding with $L(x)=(1-\mathrm{sgn}(x))/2$ is Hamming decoding
-- statement:
--   This is the identity of Section 9.4.3 showing that loss-based ECOC decoding (9.19) with the loss $L(x)=\frac{1-\operatorname{sgn}(x)}{2}$ coincides with Hamming decoding (9.18).
--
--   Let $M\in\{-1,+1\}^{k\times c}$ be a binary code matrix with entries $m_{lj}$ and rows $M_l$, and let $w=(h_1(x),\dots,h_c(x))\in\{-1,+1\}^c$ be a vector of binary predictions. Then for every class $l\in[k]$,
--   $$
--   \sum_{j=1}^c \frac{1-\operatorname{sgn}(m_{lj}\,h_j(x))}{2}=d_H\big(M_l,h(x)\big),
--   $$
--   where $d_H$ denotes Hamming distance. Hence the argmin in (9.19) with this loss is the argmin in (9.18).
--
--   **Formalization Note** Entries and predictions are real numbers assumed to lie in $\{-1,+1\}$; $\operatorname{sgn}$ is `Real.sign`.
-- source:
--   Mohri, Rostamizadeh, Talwalkar, Foundations of Machine Learning (2nd ed., 2018), Section 9.4.3 (Error-correcting output codes), eq. (9.19) and the identity following it, p. 232

import Mathlib

namespace FoundationsML.MultiClass

theorem ecoc_margin_loss_eq_hamming {k c : ℕ} (M : Fin k → Fin c → ℝ) (w : Fin c → ℝ)
    (hM : ∀ l j, M l j = 1 ∨ M l j = -1) (hw : ∀ j, w j = 1 ∨ w j = -1) (l : Fin k) :
    ∑ j, (1 - Real.sign (M l j * w j)) / 2 = (hammingDist (M l) w : ℝ) := by sorry

end FoundationsML.MultiClass
