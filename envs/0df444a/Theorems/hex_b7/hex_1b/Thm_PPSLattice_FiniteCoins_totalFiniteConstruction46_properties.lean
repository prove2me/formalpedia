-- Prove2me | Theorems.hex_b7.hex_1b.Thm_PPSLattice_FiniteCoins_totalFiniteConstruction46_properties
-- name    : PPSLattice.FiniteCoins.totalFiniteConstruction46_properties
-- status  : Proved
-- author  : @studer
-- created : 2026-12-09T00:55:03.193294+00:00
-- url     : https://prove2.me/theorems/b71bafa1-955f-5d1e-9a8c-4979b02e5797
-- title:
--   Efficiency, perfect correctness, full compactness, and uniform public ciphertexts for the finite PPS construction
-- statement:
--   The concrete finite-coin PPS scheme with raw ciphertexts satisfies all six algorithmic efficiency contracts, perfect correctness, full compactness of all supported objects, and exact uniformity of public-key ciphertexts under the stated primitive and noise assumptions.
-- source:
--   Definition 4.1, Construction 4.6 and Claim 4.10 of Goyal–Yadugiri, New Results in Adaptively-Secure Broadcast Encryption and Succinct Computational Secret Sharing from Standard Lattices.

import Definitions.hex_61.hex_0e.Def_PPSLattice_PPTSampler
import Definitions.hex_df.hex_91.Def_PPSLattice_Params_Valid
import Definitions.hex_8a.hex_31.Def_QuantumMaxCutFiniteNumericRuntime
import Definitions.hex_87.hex_cb.Def_PPSLattice_encBin
import Definitions.hex_c3.hex_f7.Def_AvoidPlast_fixedBits
import Theorems.hex_ce.hex_7b.Thm_PPADSIS_SubexpSIS_Sim_poly_of_polyTimeComputable
import Theorems.hex_1d.hex_08.Thm_PPSLattice_PolyTimeOn_outputLength_le_pow_of_inputLength_le_pow
import Theorems.hex_35.hex_c5.Thm_PPSLattice_polyTimeComputable_encNat_padded_length_pow
import Definitions.hex_f2.hex_21.Def_PPSLattice_ActualFiniteConstruction46
import Definitions.hex_e6.hex_e7.Def_PPSLattice_TotalFiniteConstruction46
import Definitions.hex_09.hex_18.Def_PPSLattice_FigParts
import Definitions.hex_25.hex_85.Def_PPSLattice_HomEval_Efficient
import Definitions.hex_a0.hex_77.Def_PPSLattice_SEPRF_Efficient
import Definitions.hex_1c.hex_60.Def_PPSLattice_Garb_Efficient
import Definitions.hex_40.hex_ff.Def_PPSLattice_Garb_IsBlindGarb
import Definitions.hex_f6.hex_7c.Def_RestrictedDec_encOpt
import Definitions.hex_40.hex_84.Def_PPSLattice_PPS_FullyCompact
import Definitions.hex_40.hex_b3.Def_PPSLattice_RawCipherRecode
import Theorems.hex_92.hex_c6.Thm_PPSLattice_FiniteCoins_pptSampler_construction46FiniteGSetup
import Theorems.hex_10.hex_03.Thm_PPSLattice_FiniteCoins_sourcePreparedSkEnc_poly
import Theorems.hex_f6.hex_13.Thm_PPSLattice_FiniteCoins_membershipCircuitCode_polyTimeOn
import Theorems.hex_52.hex_ef.Thm_PPSLattice_FiniteCoins_pptSampler_construction46FiniteSkEnc
import Theorems.hex_32.hex_b2.Thm_PPSLattice_FiniteCoins_finiteConstruction46_correct
import Theorems.hex_ce.hex_1e.Thm_PPSLattice_FiniteCoins_construction46_garbled_length_poly_positive
import Theorems.hex_57.hex_cd.Thm_PPSLattice_FiniteCoins_rawCipherRecode_properties
open QAlgorithms.Complexity
set_option autoImplicit false

namespace PPSLattice.FiniteCoins

theorem totalFiniteConstruction46_properties (P : Params) (c : ℕ) (hP : P.Valid c)
    (K : Str → RestrictedDec.Circuit) (sC : ℕ → ℕ → ℕ → ℕ → ℕ) (hK : FigCompilerValid K sC)
    (H : HomEval) (hHE : H.Efficient) (hHV : H.Valid c)
    (F : SEPRF) (hFE : F.Efficient) (hFV : F.IsSEPRF)
    (G : Garb) (hGE : G.Efficient) (hGV : G.IsBlindGarb)
    (hGuard : ∀ lam N, 1 ≤ lam → 1 ≤ N → 4*P.B lam N+3 < P.q lam N)
    (hBudget : ∀ lam N, 1 ≤ lam → 1 ≤ N →
      smudgeRadius (P.m lam N) (P.chit lam N) +
        (Nat.clog 2 N*P.m lam N)*P.m lam N*(2*(P.chi lam N)^2+lam) *
          (P.m lam N)^(c*(dmax N+1)) ≤ P.B lam N) :
    let E := rawCipherRecode (totalFiniteConstruction46 P K sC H F G)
    E.Efficient ∧ E.Correct ∧ E.FullyCompact ∧ E.PkUniform := by sorry

end PPSLattice.FiniteCoins
