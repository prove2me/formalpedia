-- Prove2me | Theorems.hex_97.hex_7c.Thm_ModiDiscord_discord_rankone_extremal
-- name    : ModiDiscord.discord_rankone_extremal
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T11:23:18.959487+00:00
-- url     : https://prove2.me/theorems/977cdc6c-f4c2-53bf-abc4-6df00eadc375
-- title:
--   Sec. II.I.3, Eqs. (37)-(39) — discord is optimised by a rank-one extremal POVM (corrected: Eq. (39) $E^{(2)}$ read $E^{(0)}$)
-- statement:
--   For every finite-dimensional state $\rho_{AB}$:
--   1. (Eq. (37)) if $E_a=\sum_kE_{ak}$ is a fine-graining of a POVM on $A$ (each $E_{ak}\ge0$), then $S(B|\{E_{ak}\})\le S(B|\{E_a\})$;
--   2. (Eqs. (38)-(39)) if $E_a=pE^{(1)}_a+(1-p)E^{(0)}_a$ for POVMs $E^{(1)},E^{(0)}$ with the same outcomes and $p\in[0,1]$, then $S(B|\{E_a\})\ge pS(B|\{E^{(1)}_a\})+(1-p)S(B|\{E^{(0)}_a\})$;
--   3. the minimum of $S(B|\{E_a\})$ over all finite-outcome POVMs on $A$ is attained by a rank-one POVM that is an extreme point of the set of POVMs with its number of outcomes.
--
--   Differences from the source:
--   - correction: Eq. (39): S(B|{E_a}) ≥ p S(B|{E^(1)_a}) + (1 − p) S(B|{E^(2)_a}) → (1 − p) · measCondEntropy ρ E⁰; reason: typo: the decomposition defined two lines above is E_a = p E^(1)_a + (1 − p) E^(0)_a with j = 0, 1; there is no E^(2)
--   - reading: 'It is therefore optimal to choose a rank-one POVM … has to be extremal' → ∃ a rank-one POVM E extreme among the POVMs with its outcome set whose S(B|E) equals the infimum over all finite-outcome POVMs; reason: the optimality claim as an attainment statement; rank-one and extremal are both required, as the page's argument gives (not every extreme POVM is rank one)
--   - encoding: fine-graining E_a = Σ_k E_ak → F : (a : Fin n) → Fin (k a) → Matrix, the refined POVM indexed by the sigma type Σ a, Fin (k a); reason: any number of refinements per outcome; same instances
-- source:
--   Modi, Brodutch, Cable, Paterek, Vedral, The classical-quantum boundary for correlations: discord and related measures, arXiv:1112.6238v3, Sec. II.I.3, Eqs. (37)-(39), p. 11

import Definitions.hex_95.hex_f3.Def_ModiDiscord_Discord
import Definitions.hex_b5.hex_84.Def_DattaDiscord_IsRankOnePOVM

open scoped ComplexConjugate ComplexOrder Kronecker Matrix

namespace ModiDiscord

/-- **Discord is optimised by rank-one extremal POVMs** (Modi et al., arXiv:1112.6238v3,
Sec. II.I.3, Eqs. (37)-(39), p. 11). For every finite-dimensional state `ρ_AB`:
(i) fine-graining a POVM `E_a = Σ_k E_{ak}` on `A` does not increase
`S(B|{E_a}) = Σ_a p_a S(ρ_{B|a})`; (ii) for `E_a = p E¹_a + (1 − p) E⁰_a`,
`S(B|{E_a}) ≥ p S(B|{E¹_a}) + (1 − p) S(B|{E⁰_a})` (Eq. (39)); (iii) the minimum of `S(B|{E_a})`
over all finite-outcome POVMs on `A` is attained by a rank-one POVM that is an extreme point of the
set of POVMs with its number of outcomes. -/
theorem discord_rankone_extremal {A B : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    (ρ : Matrix (A × B) (A × B) ℂ) (hρ : QAlgorithms.IsDensityMatrix ρ) :
    (∀ (n : ℕ) (E : Fin n → Matrix A A ℂ) (k : Fin n → ℕ) (F : (a : Fin n) → Fin (k a) → Matrix A A ℂ),
        QAlgorithms.IsPOVM E → (∀ a j, (F a j).PosSemidef) → (∀ a, ∑ j, F a j = E a) →
        measCondEntropy ρ (fun aj : (a : Fin n) × Fin (k a) => F aj.1 aj.2) ≤ measCondEntropy ρ E) ∧
    (∀ (n : ℕ) (E₁ E₀ : Fin n → Matrix A A ℂ) (p : ℝ), QAlgorithms.IsPOVM E₁ →
        QAlgorithms.IsPOVM E₀ → 0 ≤ p → p ≤ 1 →
        p * measCondEntropy ρ E₁ + (1 - p) * measCondEntropy ρ E₀ ≤
          measCondEntropy ρ (fun a => (p : ℂ) • E₁ a + ((1 - p : ℝ) : ℂ) • E₀ a)) ∧
    (∃ (n : ℕ) (E : Fin n → Matrix A A ℂ), DattaDiscord.IsRankOnePOVM E ∧ IsExtremePOVM E ∧
        measCondEntropy ρ E = sInf {x : ℝ | ∃ (m : ℕ) (F : Fin m → Matrix A A ℂ),
          QAlgorithms.IsPOVM F ∧ x = measCondEntropy ρ F}) := by sorry

end ModiDiscord
