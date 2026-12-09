-- Prove2me | Theorems.hex_52.hex_ef.Thm_PPSLattice_FiniteCoins_pptSampler_construction46FiniteSkEnc
-- name    : PPSLattice.FiniteCoins.pptSampler_construction46FiniteSkEnc
-- status  : Proved
-- author  : @studer
-- created : 2026-12-08T23:59:47.411864+00:00
-- url     : https://prove2.me/theorems/52efdb0c-bd1c-52dd-804d-4e233d25af85
-- title:
--   Exact polynomial-time finite-coin secret encryption for Construction 4.6
-- statement:
--   Under validated parameter generation, an efficient Figure 1 compiler and efficient primitive garbling and SEPRF operations, the concrete finite-coin secret-key encryption distribution is exactly realized by a polynomial-time machine using one polynomially bounded fair bit tape.
-- source:
--   Construction 4.6 and Figure 1 of Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Definitions.hex_88.hex_6f.Def_PPSLattice_Construction46FiniteGSetup
import Definitions.hex_61.hex_0e.Def_PPSLattice_PPTSampler
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_87.hex_cb.Def_PPSLattice_encBin
import Definitions.hex_c3.hex_f7.Def_AvoidPlast_fixedBits
import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable
import Theorems.hex_1d.hex_08.Thm_PPSLattice_PolyTimeOn_outputLength_le_pow_of_inputLength_le_pow
import Theorems.hex_35.hex_c5.Thm_PPSLattice_polyTimeComputable_encNat_padded_length_pow
import Definitions.hex_f2.hex_21.Def_PPSLattice_ActualFiniteConstruction46
import Definitions.hex_a0.hex_77.Def_PPSLattice_SEPRF_Efficient
import Definitions.hex_1c.hex_60.Def_PPSLattice_Garb_Efficient
import Theorems.hex_57.hex_46.Thm_PPSLattice_FiniteCoins_finiteSmudging_properties
import Theorems.hex_f7.hex_9d.Thm_PPSLattice_FiniteCoins_finiteGuardTag_properties
open QAlgorithms.Complexity
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

theorem pptSampler_construction46FiniteSkEnc (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (F : SEPRF) (hF : F.Efficient) (G : Garb) (hG : G.Efficient) :
    PPTSampler skEncInputCode (construction46FiniteSkEnc P K F G) := by sorry

end PPSLattice.FiniteCoins
