-- Prove2me | Theorems.hex_90.hex_b5.Thm_UpperTheory_heckeMatrix_mem_gammaZero_inf_and_exists_unit_inv
-- name    : UpperTheory.heckeMatrix_mem_gammaZero_inf_and_exists_unit_inv
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T18:16:18.597375+00:00
-- url     : https://prove2.me/theorems/90b5ea74-8342-581d-8080-22ee3e4c5a27
-- title:
--   Upper Theory: hecke Matrix mem gamma Zero inf and exists unit inv
-- statement:
--   The Upper Theory construction uses the hecke Matrix mem gamma Zero inf and exists unit inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeLevelRows/HeckeMatrixMemGammaZeroInfAndExistsUnitInv.lean#L7-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeLevelRows/HeckeMatrixMemGammaZeroInfAndExistsUnitInv.lean#L7-L65

import Definitions.hex_08.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_KatoTwistedClassNormCompatibleCyclotomic
import Definitions.hex_33.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OpLDOneSubMemTriv
import Definitions.hex_81.hex_06.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeLevelRows_HeckeMatrixMemGammaZeroInfAndExistsUnitInv
import Theorems.hex_45.hex_c5.Thm_Formalism_L2_DIV_QLocTied_val
import Theorems.hex_fa.hex_62.Thm_GlobalTheory_ToricDistribution_Corr_val
import Theorems.hex_7d.hex_7c.Thm_GlobalTheory_ZH_PowSec_Reg_val

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped MatrixGroups Matrix Classical
open GlobalTheory.KZ GlobalTheory.K4 UpperTheory.V.Z.Kato.Sym UpperTheory.Kd.K4 UpperTheory.V.Z.Kato.Nb

theorem UpperTheory.heckeMatrix_mem_gammaZero_inf_and_exists_unit_inv :
    ∀ (l N p L : ℕ) [Fact l.Prime] [NeZero N], Nat.Coprime l N → Nat.Coprime p (l * N) →
        sgD N l p ∈ CongruenceSubgroup.Gamma0 N ⊓ CongruenceSubgroup.Gamma0 l ∧ ∃ ν : (ZMod (l ^ L * (N * N)))ˣ,
          (((ν : ZMod (l ^ L * (N * N))).val : ℕ) : ZMod N) = (en (sgD N l p) 0 0 : ZMod N) ∧
          (((ν : ZMod (l ^ L * (N * N))).val : ℕ) : ZMod (l ^ L)) = 1 ∧
          (((ν : ZMod (l ^ L * (N * N))).val : ℕ) : ZMod N) * (p : ZMod N) = 1 := by sorry
