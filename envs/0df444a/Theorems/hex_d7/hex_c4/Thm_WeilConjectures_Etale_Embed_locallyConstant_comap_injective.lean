-- Prove2me | Theorems.hex_d7.hex_c4.Thm_WeilConjectures_Etale_Embed_locallyConstant_comap_injective
-- name    : WeilConjectures.Etale.Embed.locallyConstant_comap_injective
-- status  : Proved
-- author  : @Idealson
-- created : 2026-12-01T15:14:11.532208+00:00
-- url     : https://prove2.me/theorems/d7c4db58-423a-5946-a4b0-19bf496cd9d6
-- title:
--   An injective ring map induces an injection on locally constant functions
-- statement:
--   For an injective ring map $\varphi:R\to R'$ and an abelian group $M$, pulling back locally constant $M$-valued functions along $\operatorname{Spec}R'\to\operatorname{Spec}R$ is injective.
-- source:
--   Auxiliary lemma of this formalization, no specific source. Lean formalization: this project (Lean v4.33.1, Mathlib 0df444a).

import Mathlib

open TensorProduct
variable {R R' : Type*} [CommRing R] [CommRing R'] {M : Type*} [AddCommGroup M]

theorem WeilConjectures.Etale.Embed.locallyConstant_comap_injective (φ : R →+* R') (hφ : Function.Injective φ) :
    Function.Injective fun F : LocallyConstant (PrimeSpectrum R) M ↦
      F.comap ⟨PrimeSpectrum.comap φ, PrimeSpectrum.continuous_comap φ⟩ := by sorry
