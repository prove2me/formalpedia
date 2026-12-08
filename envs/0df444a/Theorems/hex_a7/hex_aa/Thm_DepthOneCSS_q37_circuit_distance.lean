-- Prove2me | Theorems.hex_a7.hex_aa.Thm_DepthOneCSS_q37_circuit_distance
-- name    : DepthOneCSS.q37_circuit_distance
-- status  : Open
-- author  : @Iris Ye
-- created : 2026-12-08T05:17:23.663472+00:00
-- url     : https://prove2.me/theorems/a7aa4b82-775d-5b3d-8758-b3d5d9f582d6
-- title:
--   Circuit distance of the $Q_{37}$ extraction round — $d_{\mathrm{circ}}=7$ for every number of rounds
-- statement:
--   For the extraction round of Table IV and Figure 5 (36 one-ancilla gadgets, 15 flags, 192 CNOTs in 12 layers), with faults after every CNOT, idle step, reset and measurement, an ideal encoding and an ideal final readout of all checks and of the logical, and any number $R\ge1$ of identical rounds, the fewest faults that flip a logical observable without flipping any detector is $d_{\mathrm{circ}}=7=d$.
--
--   Differences from the source:
--   - encoding: Q37, the code obtained from lift:ghz37 by the 304-CNOT final circuit (not listed) → q37: the positive CSS code whose stabilizer spaces are spanned by the 18 + 18 checks of Table IV, transcribed from the page image (p. 22); reason: the paper states that the final circuit reproduces exactly the stabilizer spaces of Table IV; the circuit itself is not printed
--   - encoding: the CNOT layers of Figure 5 → roundSchedule, the 192 CNOTs with their layers extracted from the vector drawing of p. 23; per-check CNOT orders agree with Table IV and flag CNOTs with its flag intervals; reason: the figure is the only source of the layers; transcription method in MODERATION_NOTES.md
--   - encoding: faults, detectors and logical observables of the circuit → binary Pauli-frame propagation; a fault is a nonidentity Pauli at a location (or an outcome flip); undetected = every ancilla and flag outcome unflipped and zero final syndrome; reason: standard semantics of Pauli faults in a Clifford circuit; detectors compare consecutive rounds, starting from the ideal encoding
--   - reading: 'idle step' locations; 'any number of rounds' → idle locations for every qubit not in a CNOT of a layer, after the layer; R ≥ 1; reason: with R = 0 there are no locations; a data idle during reset or readout acts like a fault after the last layer, which exists at every data qubit
-- source:
--   arXiv:2610.06730v1, Circuit distance of the Q37 extraction round (Appendix C 1, PDF 21), p. 21

import Mathlib
import Definitions.hex_ed.hex_fb.Def_DepthOneCSS_CSSCode
import Definitions.hex_61.hex_1a.Def_DepthOneCSS_Q37
import Definitions.hex_0b.hex_83.Def_DepthOneCSS_ExtractionRound

set_option autoImplicit false

open Finset Matrix Complex

namespace DepthOneCSS

/-- Circuit distance of the `Q37` extraction round (Appendix C 1, p. 21; Table IV, p. 22;
Fig. 5, p. 23). With fault locations after every CNOT, idle step, reset and measurement, an
ideal encoding and an ideal final readout of all checks and of the logical, the fewest faults
that flip a logical observable without flipping any detector is `d_circ = d = 7`, for any number
`R ≥ 1` of identical rounds. -/
theorem q37_circuit_distance : ∀ R : ℕ, 1 ≤ R → circuitDistance R = 7 := by sorry

end DepthOneCSS
