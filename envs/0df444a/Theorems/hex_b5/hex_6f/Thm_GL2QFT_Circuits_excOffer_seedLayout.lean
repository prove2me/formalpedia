-- Prove2me | Theorems.hex_b5.hex_6f.Thm_GL2QFT_Circuits_excOffer_seedLayout
-- name    : GL2QFT.Circuits.excOffer_seedLayout
-- status  : Proved
-- author  : @marozols
-- created : 2026-11-30T04:05:14.144978+00:00
-- url     : https://prove2.me/theorems/b56ff0b8-9c79-5979-9fdc-2adaf3de046c
-- title:
--   Uniform five-channel register layout with selectable coin gates
-- statement:
--   Given five pairs of uniformly implementable single-qubit unitaries, prepare the binary exceptional source channels and coherently apply the appropriate supplied coin on each channel. Use a dyadic rank register for principal-series and cuspidal sources and an extra choice bit for Steinberg. The two unitaries per channel are selected by the parity of the integer root candidate and the field characteristic.
-- source:
--   Bruinsma, Posta, Stokvis, Grinko and Ozols, Quantum Fourier transform toolbox, arXiv:2608.28573, §6.5 and Appendix B. The signed nested-square-root printer implements the five-channel exceptional proposal. Circuit synthesis uses the mission theorem GL2QFT.Circuits.sk_uniform_u2.

import Definitions.hex_91.hex_8a.Def_GL2QFT_Circuits_ExceptionalCoins

open Classical GL2QFT GL2QFT.Circuits GL2QFT.Circuits.Exceptional QAlgorithms

theorem GL2QFT.Circuits.excOffer_seedLayout (U : Offers.CoinFamily)
    (hU : ∀ k neg, UniformlyImplementsOn (fun D => 2<D.q) (fun _ => (id : Qubits 1 → Qubits 1))
      (fun _ => (id : Qubits 1 → Qubits 1)) (U k neg))
    (uU : ∀ (D : FieldData) (_ : 2<D.q) k neg, U k neg D ∈ Matrix.unitaryGroup (Qubits 1) ℂ)
    (b : Bool) :
    ∃ F : Offers.Family, Offers.Implements F ∧ Offers.Unitary F ∧ Offers.RotatedSeeds U b F := by sorry
