-- Prove2me | Theorems.hex_59.hex_e3.Thm_AffineStorage_Ruin_rho_zero_lt_one
-- name    : AffineStorage.Ruin.rho_zero_lt_one
-- status  : Proved
-- author  : @opfromthestart
-- created : 2026-12-12T03:29:52.344888+00:00
-- url     : https://prove2.me/theorems/59e39995-b95c-5854-bc3b-0ea46112f16b
-- title:
--   The ruin probability at zero initial capital is strictly below one
-- statement:
--   With zero initial capital the ruin probability is strictly below one: $\varrho(0)<1$.
--
--   This is the third strict conjunct of `AffineStorage.Ruin.phi_infty_eq_rho_zero`. Even with the penalty bound $\varrho(0)\le \mathbb{P}(\tau_0<T_\nu)\le 1$ one only gets non-strictness; strictness needs a deficit on a set of positive measure, e.g. $\mathbb{P}(\tau_0\ge T_\nu)>0$: the surplus started at $0$ satisfies $X_s=(p/r)(e^{rs}-1)>0$ for $0<s<\min(T^+_0,T^-_0)$, so $\tau_0>0$ almost surely, while $\mathbb{P}(T_\nu\le s)>0$ for every $s>0$ (exponential horizon). Converting a deficit on a positive-measure event into a strict inequality of integrals requires measurability of the $s$-integrand (`integral_eq_zero_iff` needs `AEStronglyMeasurable`), i.e. the `rho_measurable` child.
-- source:
--   Boxma and Mandjes (2021), Affine storage and insurance risk models, §2; regularity facts required by the Laplace-transform reduction of AffineStorage.Ruin.phi_infty_eq_rho_zero (see actuarial_work/storage/attempt_phi/REPORT.md §§3-5)

import Mathlib
import Definitions.hex_58.hex_07.Def_AffineStorage_Ruin_Model
open MeasureTheory ProbabilityTheory Filter Topology Set
open scoped Topology Pointwise ENNReal

namespace AffineStorage.Ruin

theorem rho_zero_lt_one (P : Params) (hS : P.Standing) {Ω : Type*} [MeasurableSpace Ω]
    (B : Basis Ω) (hB : B.IsValid P) :
    rho B P 0 < 1 := by sorry

end AffineStorage.Ruin
