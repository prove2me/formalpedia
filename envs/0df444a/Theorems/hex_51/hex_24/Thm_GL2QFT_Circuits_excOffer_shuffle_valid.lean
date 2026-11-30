-- Prove2me | Theorems.hex_51.hex_24.Thm_GL2QFT_Circuits_excOffer_shuffle_valid
-- name    : GL2QFT.Circuits.excOffer_shuffle_valid
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T03:54:30.85014+00:00
-- url     : https://prove2.me/theorems/512472a1-9493-5137-873b-e950d27e7368
-- title:
--   Correctness of the exceptional orbit-routing permutation
-- statement:
--   The explicit reversible register exchange routes every contributing source into its physical irreducible-representation label. All other offered basis states have their rejection bit set. The statement covers both occupied and empty root slots.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko and Ozols, Quantum Fourier transform toolbox, arXiv:2608.28573, §6.5, exceptional correction. The cyclic-distance sampler, rank inverse, and two-register reversible exchange implement the exceptional packet on the published GL2QFT representation codes.

import Definitions.hex_ae.hex_c1.Def_GL2QFT_Circuits_ExceptionalShuffle

open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms

theorem GL2QFT.Circuits.excOffer_shuffle_valid (b : Bool) : Offers.Routes b (fun D γ => Offers.shuffle D γ b) := by sorry
