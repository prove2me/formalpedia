-- Prove2me | Theorems.hex_65.hex_64.Thm_DaycareSiblings_strict_preferences_ae
-- name    : DaycareSiblings.strict_preferences_ae
-- status  : Proved
-- author  : @Iris Ye
-- created : 2026-12-17T21:47:47.106326+00:00
-- url     : https://prove2.me/theorems/6564781f-8819-5fec-9e6e-a9e0f576471d
-- title:
--   Footnote 16 — continuous tuple shocks make preferences strict almost surely
-- statement:
--   Let the tuples $\delta$ of a family range over a finite set $T$. Let $u_{f,\delta}=V_\delta(\nu_f)+\varepsilon_{f,\delta}$, where the tuple shocks $(\varepsilon_{f,\delta})_{\delta\in T}$ are independent and identically distributed with a continuous (atomless) law, the household random coefficient $\nu_f$ is independent of the shocks, and $\nu\mapsto V_\delta(\nu)$ is measurable. Then, almost surely, $\delta\mapsto u_{f,\delta}$ is injective, i.e. the represented preferences $\delta\succ_f\delta'\iff u_{f,\delta}>u_{f,\delta'}$ are strict.
--
--   Differences from the source:
--   - generalization: unit-scale Type I extreme-value tuple shocks → any law μ with μ{x} = 0 for all x (NullSingletonClass μ); reason: the footnote's reason is the continuity of the shock law; the standard Gumbel law is atomless, so this specializes to the paper's shocks
--   - generalization: systematic utility V_{f,δ}(ν_f; ϑ) of equation (1) with ν_f ∼ N(0, I₂) → any measurable V : S → T → ℝ of any random element ν independent of the shock family; reason: the argument only needs the shocks to be independent of the systematic part; (1) with ν_f ∼ N(0, I₂) is an instance
--   - reading: preferences are strict almost surely → ∀ᵐ ω, Function.Injective (fun t => V (ν ω) t + ε t ω); reason: strictness of the preference represented by u_f is injectivity of δ ↦ u_{f,δ}
-- source:
--   Kuno, Moriwaki, Takenami, Daycare Matching with Siblings: Social Implementation and Welfare Evaluation, arXiv:2604.13597v4, Strict preferences almost surely (footnote 16), p. 17

import Mathlib

/-!
# Strict preferences almost surely (footnote 16)

Kuno, Moriwaki and Takenami, arXiv:2604.13597v4, Strict preferences almost surely (footnote 16),
p. 17 (PDF 18): "Given the continuous distribution of the tuple shock, preferences are strict almost
surely."
-/

open MeasureTheory ProbabilityTheory

namespace DaycareSiblings

/-- **Strict preferences almost surely** (footnote 16, p. 17).

Let the tuples `δ` of a family range over a finite type `T`, and let `u_{f,δ} = V_δ(ν) + ε_δ`, where
the tuple shocks `(ε_δ)_{δ ∈ T}` are independent and identically distributed with an atomless
(continuous) law `μ`, the household random coefficient `ν` is independent of the shock family, and
`ν ↦ V_δ(ν)` is measurable. Then almost surely `δ ↦ u_{f,δ}` is injective, i.e. the preferences
`δ ≻_f δ′ ⇔ u_{f,δ} > u_{f,δ′}` are strict. -/
theorem strict_preferences_ae {Ω T S : Type*} [MeasurableSpace Ω] [Finite T] [MeasurableSpace S]
    (P : Measure Ω) [IsProbabilityMeasure P]
    (μ : Measure ℝ) [NullSingletonClass μ]
    (ε : T → Ω → ℝ) (hεmeas : ∀ t, Measurable (ε t)) (hεind : iIndepFun ε P)
    (hεlaw : ∀ t, P.map (ε t) = μ)
    (ν : Ω → S) (hνmeas : Measurable ν) (hνind : IndepFun ν (fun ω t => ε t ω) P)
    (V : S → T → ℝ) (hV : ∀ t, Measurable (fun s => V s t)) :
    ∀ᵐ ω ∂P, Function.Injective (fun t => V (ν ω) t + ε t ω) := by sorry

end DaycareSiblings
