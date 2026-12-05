-- Prove2me | Theorems.hex_90.hex_8d.Thm_WeilConjectures_Etale_B7_ext_basicOpen_eq_zero
-- name    : WeilConjectures.Etale.B7.ext_basicOpen_eq_zero
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-02T07:08:34.317708+00:00
-- url     : https://prove2.me/theorems/908dea8c-a79d-520a-89c3-0fe058ece38f
-- title:
--   Zariski-local vanishing plus vanishing of $H^1$ on basic opens gives vanishing on basic opens
-- statement:
--   Let $S$ be a ring and $G$ an abelian sheaf on $(\operatorname{Spec}S)_{ét}$. Assume that every class in $\operatorname{Ext}^{q+1}(\mathbb Z[O],G)$, for $O$ open, vanishes on a basic open neighbourhood of each point of $O$, and that $\operatorname{Ext}^1(\mathbb Z[D(h)],G)=0$ for every $h\in S$. Then $\operatorname{Ext}^{q+1}(\mathbb Z[D(h)],G)=0$ for every basic open $D(h)$ and every $q$.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib
import Definitions.hex_2e.hex_30.Def_WeilConjectures_Etale_OpenRestrictionExt

open WeilConjectures WeilConjectures.Etale
open WeilConjectures.Etale.B7
open CategoryTheory CategoryTheory.Limits Opposite Abelian AlgebraicGeometry
set_option backward.isDefEq.respectTransparency.types false
set_option backward.isDefEq.respectTransparency false
universe u
variable {S : Type u} [CommRing S]
local notation "𝕏" => Torsor.SpecR S

theorem WeilConjectures.Etale.B7.ext_basicOpen_eq_zero (G : FiniteFields.Etale.SmallEtaleAbelianSheaf 𝕏)
    (hZar : ∀ (q : ℕ) (O : (𝕏).Opens)
      (ξ : Ext (freeSheaf (Scheme.smallEtaleTopology 𝕏) (oE O)) G (q + 1)) (P : 𝕏), P ∈ O →
        ∃ u : S, P ∈ PrimeSpectrum.basicOpen u ∧ ∃ hle : (PrimeSpectrum.basicOpen u : (𝕏).Opens) ≤ O,
          resO hle ξ = 0)
    (h1 : ∀ (h : S) (ξ : Ext (freeSheaf (Scheme.smallEtaleTopology 𝕏) (oE (bO S h))) G 1), ξ = 0)
    (q : ℕ) : ∀ (O : (𝕏).Opens), (∃ h : S, O = bO S h) →
      ∀ ξ : Ext (freeSheaf (Scheme.smallEtaleTopology 𝕏) (oE O)) G (q + 1), ξ = 0 := by sorry
