-- Prove2me | Theorems.hex_9b.hex_e9.Thm_WolfBosonicCap_gaussian_lower_bound_chain
-- name    : WolfBosonicCap.gaussian_lower_bound_chain
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T07:27:37.411092+00:00
-- url     : https://prove2.me/theorems/9be982ec-a9a5-560e-b89f-b9d3671f6a60
-- title:
--   Eq. (6) — Gaussian lower bound chain $Q(T)\ge D_\leftarrow(\rho_T)\ge D_\leftarrow(\mathcal G(\rho_T))\ge Q(T_G)$
-- statement:
--   Let $T$ be an arbitrary channel, not necessarily Gaussian, from $N_{\mathrm{in}}$ modes to Alice's $N_A$ modes. Let $\psi$ be an arbitrary state of the input modes and of any number $N_B$ of reference modes held by Bob, such that $\rho_T=(T\otimes\mathrm{id})(\psi)$ has finite second moments. Let $\mathcal G(\rho_T)$ be the Gaussian state with the same first moments and covariance matrix. For every matrix $X$, let $T_G$ be the teleportation channel of Eqs. (4)–(5): the standard protocol through $\mathcal G(\rho_T)$ with displacement matrix $\sqrt2X$, $X$ a $2N_B\times2N_A$ matrix (Bob teleports a state of $N_B$ modes to Alice's $N_A$ modes). Then
--   $$Q(T)\ge D_\leftarrow(\rho_T)\ge D_\leftarrow(\mathcal G(\rho_T))\ge Q(T_G),$$
--   where $D_\leftarrow$ is the distillable entanglement under one-way communication from Bob to Alice.
--
--   Differences from the source:
--   - encoding: N bosonic modes with canonical operators R, density operators and channels on L²(ℝ^N) → Fock-basis arrays on ℓ²(M → ℕ) for a finite mode type M; trace class, density operators and channels (CPTP on trace class, all finite amplifications) from the published Dependency50.P33; W_ξ = e^{iξ·R} as the product of the published Fock displacement matrices (Dependency50.P39); reason: unitarily equivalent model (Hermite functions); no cutoff; the same instances
--   - encoding: Q(T) = lim_n (1/n) sup_ρ J(ρ, T^{⊗n}) (Eq. (7)), possibly +∞ → qCap T = ⨆_{n ≥ 1} (1/n) ⨆_ρ J(ρ, T^{⊗n}) in EReal, T^{⊗n} a chosen channel with T^{⊗n}(⊗ρᵢ) = ⊗T(ρᵢ); reason: a_n = sup_ρ J(ρ, T^{⊗n}) ≥ 0 is superadditive (product inputs), so by Fekete's lemma the limit exists in [0, ∞] and equals sup_n a_n/n; the tensor power is unique on trace class
--   - reading: sup over all input states ρ in Eq. (7) → sup over input density operators with finite second moments (χ_ρ of class C²); reason: the class on which the paper's covariance-matrix arguments operate and the entropies of Gaussian-channel outputs are finite; one domain for every item (planning reading, BRIEF repair of Eq. (11))
--   - encoding: J(ρ, T) = S(T(ρ)) − S((T ⊗ id)(ψ)), ψ a purification (Eq. (8)), log base 2 → cohInfo ρ T = (I(ρ, T) − S(ρ))/ln 2 with the published mutual information I(ρ, T) = D((T⊗id)(ψ) ‖ T(ρ) ⊗ ρ_R) and entropy (Frontier18.P01, nats); reason: equal to the printed difference whenever the entropies are finite (I = S(T(ρ)) + S(ρ) − S((T⊗id)ψ)); finite for every input of finite entropy (I ≤ 2S(ρ)), so no ∞ − ∞ arises
--   - encoding: d_k = tr[ρR_k], Γ_kl = tr[ρ{R_k − d_k, R_l − d_l}_+], finite second moments → d_k = −i∂_kχ_ρ(0), Γ_kl = −2∂_k∂_lχ_ρ(0) − 2d_kd_l, finite second moments := χ_ρ is C²; reason: χ_ρ(tξ) is the characteristic function of the distribution of ξ·R in ρ; the identities are the standard moment formulas, with the same values
--   - reading: D← under LOCC protocols with one-way communication (outcomes possibly continuous) → Bob's instruments with countably many outcomes, Alice's channels conditioned on the outcome, fidelity ≥ 1 − ε for ⌊nR⌋ ebits for all large n; reason: the standard asymptotic definition [10]; countable instruments approximate continuous ones with arbitrarily small fidelity loss, so the rates coincide
--   - reading: teleportation conventions (beam splitter, which port measures Q or P, sign of the displacement) → Bob measures (Q_in + Q_B)/√2 and (P_in − P_B)/√2, Alice shifts by √2Xᵀm; reason: fixed so that the protocol yields Λ = diag(1, −1, …) as printed in Eq. (5)
--   - generalization: teleportation channel T_G of Eqs. (4)–(5), defined on p. 1 for a resource with N_A = N_B → T_G for any numbers N_A (Alice, channel output) and N_B (Bob, reference of ψ), the same protocol with a 2N_B × 2N_A displacement matrix X; reason: the source states Eq. (6) for arbitrary T and ψ (p. 2), so the reference of ψ may have any number of modes; the protocol and the argument for the last inequality (one-way LOCC simulation of T_G from copies of G(ρ_T)) use N_A = N_B nowhere; with N_B = N_A it is the source's T_G
-- source:
--   M. M. Wolf, D. Pérez-García, G. Giedke, Quantum Capacities of Bosonic Channels, arXiv:quant-ph/0606132v1, Eq. (6) and the following paragraphs, p. 2

import Mathlib
import Definitions.hex_cb.hex_b4.Def_QAlgorithms_Papers_Independent_Dependency50_P33
import Definitions.hex_17.hex_43.Def_QAlgorithms_Papers_Independent_Frontier18_P01
import Definitions.hex_43.hex_5e.Def_WolfBosonicCap_PhaseSpace
import Definitions.hex_e0.hex_d7.Def_WolfBosonicCap_Moments
import Definitions.hex_d3.hex_a1.Def_WolfBosonicCap_Composite
import Definitions.hex_73.hex_19.Def_WolfBosonicCap_GaussianChannel
import Definitions.hex_75.hex_71.Def_WolfBosonicCap_Capacity
import Definitions.hex_7a.hex_4f.Def_WolfBosonicCap_Degradable
import Definitions.hex_bc.hex_93.Def_WolfBosonicCap_OneWayDistillation
import Definitions.hex_fc.hex_57.Def_WolfBosonicCap_Teleportation

open Matrix
open scoped ComplexOrder
open QAlgorithms.Papers.Independent.Dependency50.P33 (IsDensity IsTraceClass IsTraceClassChannel)

attribute [local instance] Classical.propDecidable

namespace WolfBosonicCap

/-- Eq. (6) (arXiv:quant-ph/0606132v1, p. 2): for an arbitrary channel `T` from the modes `MIn` to
Alice's modes `MA`, an arbitrary state `ψ` of the input modes and Bob's reference modes `MB`
such that `ρ_T = (T ⊗ id)(ψ)` has finite second moments, and every displacement matrix `X`:
`Q(T) ≥ D←(ρ_T) ≥ D←(G(ρ_T)) ≥ Q(T_G)`, `T_G` the teleportation channel through `G(ρ_T)`. -/
theorem gaussian_lower_bound_chain {MIn MA MB : Type} [Fintype MIn] [Fintype MA] [Fintype MB]
    (T : Op MIn → Op MA) (hT : IsTraceClassChannel T) (ψ : Op (MIn ⊕ MB)) (hψ : IsDensity ψ)
    (hmom : HasFiniteSecondMoments (applyFirst T ψ)) (X : Matrix (Phase MB) (Phase MA) ℝ) :
    oneWayDistillable (splitOp (applyFirst T ψ)) ≤ qCap T ∧
    oneWayDistillable (splitOp (gaussify (applyFirst T ψ))) ≤
      oneWayDistillable (splitOp (applyFirst T ψ)) ∧
    qCap (teleportOut (gaussify (applyFirst T ψ)) X) ≤
      oneWayDistillable (splitOp (gaussify (applyFirst T ψ))) := by sorry

end WolfBosonicCap
