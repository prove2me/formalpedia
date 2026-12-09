-- Prove2me | Theorems.hex_a4.hex_c1.Thm_PPSLattice_FiniteCoins_rawCipherRecode_game_simulation
-- name    : PPSLattice.FiniteCoins.rawCipherRecode_game_simulation
-- status  : Proved
-- author  : @studer
-- created : 2026-12-09T00:49:34.271061+00:00
-- url     : https://prove2.me/theorems/a4c17cd4-93c3-5baf-b32e-f802aa7c4b76
-- title:
--   Exact reactive simulation of raw PPS ciphertext games
-- statement:
--   A valid raw-ciphertext adversary has a valid counterpart against the original tuple scheme, with exactly the same experiment distribution for both challenge flags.
-- source:
--   Definition 4.1, Construction 4.6 and Corollary 4.30 of Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Definitions.hex_40.hex_b3.Def_PPSLattice_RawCipherRecode
import Definitions.hex_da.hex_6e.Def_PPSLattice_PPS_Efficient
import Definitions.hex_40.hex_84.Def_PPSLattice_PPS_FullyCompact
import Definitions.hex_47.hex_eb.Def_PPSLattice_PPS_Correct
import Definitions.hex_85.hex_b3.Def_PPSLattice_PPS_ModeInd
import Definitions.hex_b7.hex_31.Def_PPSLattice_PPS_PayloadHiding
import Definitions.hex_b0.hex_25.Def_PPSLattice_PPS_PkUniform
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable
open QAlgorithms.Complexity

namespace PPSLattice.FiniteCoins

theorem rawCipherRecode_game_simulation (E : PPS) (A : RestrictedDec.Adversary) (hA : A.Valid) :
    ∃ B : RestrictedDec.Adversary, B.Valid ∧ ∀ payload lam,
      ppsGame payload (rawCipherRecode E) A lam = ppsGame payload E B lam := by sorry

end PPSLattice.FiniteCoins
