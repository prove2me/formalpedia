-- Prove2me | Theorems.hex_92.hex_c6.Thm_PPSLattice_FiniteCoins_pptSampler_construction46FiniteGSetup
-- name    : PPSLattice.FiniteCoins.pptSampler_construction46FiniteGSetup
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T22:47:19.318926+00:00
-- url     : https://prove2.me/theorems/92c66e8c-e203-5311-98b3-c814fcf05667
-- title:
--   Polynomial-time exact finite-coin global setup for Construction 4.6
-- statement:
--   Every mission-valid choice of parameters admits an exact polynomial-time fair-coin implementation of the finite CRS law on the same unary security parameter and binary index-space size used in the exact PPS syntax.
-- source:
--   Finite-coin global setup in Construction 4.6 of Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Definitions.hex_88.hex_6f.Def_PPSLattice_Construction46FiniteGSetup
import Definitions.hex_61.hex_0e.Def_PPSLattice_PPTSampler
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_87.hex_cb.Def_PPSLattice_encBin
import Definitions.hex_c3.hex_f7.Def_AvoidPlast_fixedBits
import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable
import Theorems.hex_1d.hex_08.Thm_PPSLattice_PolyTimeOn_outputLength_le_pow_of_inputLength_le_pow
import Theorems.hex_35.hex_c5.Thm_PPSLattice_polyTimeComputable_encNat_padded_length_pow
open QAlgorithms.Complexity
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

theorem pptSampler_construction46FiniteGSetup (P : Params) (c : ℕ) (hP : P.Valid c) :
    PPTSampler (fun a : ℕ × ℕ => BeyondDS.tup [encNat a.1,encBin a.2])
      (fun a : ℕ × ℕ => construction46FiniteGSetup P a.1 a.2) := by sorry

end PPSLattice.FiniteCoins
