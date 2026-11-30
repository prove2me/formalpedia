-- Prove2me | Theorems.hex_af.hex_25.Thm_GL2QFT_Circuits_excOffer_unrank
-- name    : GL2QFT.Circuits.excOffer_unrank
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T03:52:31.712015+00:00
-- url     : https://prove2.me/theorems/af255a63-91b7-5371-9ec0-3527358ffcc3
-- title:
--   Inverse cyclic ranking for the principal and cuspidal exceptional orbits
-- statement:
--   For each central-character root $2\alpha=\gamma$ and each binary channel $j$, the explicit arithmetic unranking function returns physical row $o$ exactly when the rank read from $o$ is $j$. This also accounts for both Steinberg choices, fixed points, and unused ranks.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko and Ozols, Quantum Fourier transform toolbox, arXiv:2608.28573, §6.5, exceptional correction. The cyclic-distance sampler, rank inverse, and two-register reversible exchange implement the exceptional packet on the published GL2QFT representation codes.

import Definitions.hex_4c.hex_34.Def_GL2QFT_Circuits_ExceptionalUnrank

open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms

theorem GL2QFT.Circuits.excOffer_unrank (D : FieldData) (hd : 2<D.q) (γ α : D.Lab) (ha : 2*α=γ)
    (o : Out D) (j : Offers.Channel D) :
    Offers.unrank D γ α j=some o ↔ Offers.sourceFor D γ α o=some j := by sorry
