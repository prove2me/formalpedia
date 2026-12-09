-- Prove2me | Theorems.hex_ce.hex_1e.Thm_PPSLattice_FiniteCoins_construction46_garbled_length_poly_positive
-- name    : PPSLattice.FiniteCoins.construction46_garbled_length_poly_positive
-- status  : Proved
-- author  : @studer
-- created : 2026-12-09T00:48:59.265282+00:00
-- url     : https://prove2.me/theorems/ce1edb23-81d1-5336-b05b-b62e67f531b4
-- title:
--   Polynomial-time exact garbled ciphertext width for PPS Construction 4.6
-- statement:
--   The original garbled-circuit length used in PPS Construction 4.6 is computable in polynomial time in unary from the public security parameter and binary recipient count on their positive domain.
-- source:
--   Construction 4.6 and Definition 4.4 of Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Definitions.hex_61.hex_0e.Def_PPSLattice_PPTSampler
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_87.hex_cb.Def_PPSLattice_encBin
import Definitions.hex_c3.hex_f7.Def_AvoidPlast_fixedBits
import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable
import Theorems.hex_1d.hex_08.Thm_PPSLattice_PolyTimeOn_outputLength_le_pow_of_inputLength_le_pow
import Theorems.hex_35.hex_c5.Thm_PPSLattice_polyTimeComputable_encNat_padded_length_pow
import Definitions.hex_09.hex_18.Def_PPSLattice_FigParts
import Definitions.hex_0c.hex_9c.Def_PPSLattice_construction46
import Definitions.hex_1c.hex_60.Def_PPSLattice_Garb_Efficient
import Definitions.hex_40.hex_ff.Def_PPSLattice_Garb_IsBlindGarb
open QAlgorithms.Complexity
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

theorem construction46_garbled_length_poly_positive (P : PPSLattice.Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ)
    (hK : PPSLattice.FigCompilerValid K sC) (G : PPSLattice.Garb) (he : G.Efficient) (hb : G.IsBlindGarb) :
    PPSLattice.PolyTimeOn
      (fun a : {v : ℕ × ℕ // 1 ≤ v.1 ∧ 1 ≤ v.2} =>
        BeyondDS.tup [encNat a.val.1,PPSLattice.encBin a.val.2])
      (fun a => encNat (PPSLattice.c46L P sC G a.val.1 a.val.2)) := by sorry

end PPSLattice.FiniteCoins
