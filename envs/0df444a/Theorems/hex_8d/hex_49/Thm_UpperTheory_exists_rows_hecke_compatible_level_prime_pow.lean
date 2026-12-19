-- Prove2me | Theorems.hex_8d.hex_49.Thm_UpperTheory_exists_rows_hecke_compatible_level_prime_pow
-- name    : UpperTheory.exists_rows_hecke_compatible_level_prime_pow
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T18:27:07.06277+00:00
-- url     : https://prove2.me/theorems/8d49dc2c-c251-5bb9-83fc-1e5712252d8c
-- title:
--   Upper Theory: exists rows hecke compatible level prime pow
-- statement:
--   The Upper Theory construction uses the exists rows hecke compatible level prime pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeLevelRows/ExistsRowsHeckeCompatibleLevelPrimePow.lean#L30-L68
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeLevelRows/ExistsRowsHeckeCompatibleLevelPrimePow.lean#L30-L68

import Definitions.hex_08.hex_78.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_KatoTwistedClassNormCompatibleCyclotomic
import Definitions.hex_9c.hex_44.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_KatoQuadraticCharacters_EulerFactorBounds_NatCastNeOfCop
import Definitions.hex_33.hex_b0.Def_Development_AbelianVarietyTheory_Definitions_Foundations_OpLDOneSubMemTriv
import Definitions.hex_9c.hex_8f.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeLevelRows_ExistsRowsHeckeCompatibleLevelPrimePow
import Theorems.hex_65.hex_67.Thm_Formalism_FourierDecayAlt_P_CapelliAbstractCharacter_IsPol_up
import Theorems.hex_68.hex_88.Thm_Formalism_G0_AllButLESmithP_up
import Theorems.hex_2c.hex_4f.Thm_Formalism_IndefR_CxPass_LevelOperators_Hyp_up
import Theorems.hex_c3.hex_73.Thm_Formalism_InvariantFactorPaths_GelfandTsetlinBases_Pieri_up
import Theorems.hex_25.hex_35.Thm_Formalism_L2_Forms_Forms0_up
import Theorems.hex_59.hex_86.Thm_Formalism_L2_Forms_FormsTied_up
import Theorems.hex_c6.hex_7e.Thm_Formalism_L2_GlobalTheoryTheory_IntegralLatticeDensity_SO_up
import Theorems.hex_86.hex_b0.Thm_Formalism_MainNotions_Lnk_up
import Theorems.hex_57.hex_5b.Thm_GlobalTheory_CommonField_HomOf_up
import Theorems.hex_19.hex_2e.Thm_GlobalTheory_Ex_OneGen_ThG_up
import Theorems.hex_1a.hex_16.Thm_GlobalTheory_TateIsoFieldExt_up
import Theorems.hex_12.hex_6b.Thm_GlobalTheory_TorsionGenerators_IsGenSystem_up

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

theorem UpperTheory.exists_rows_hecke_compatible_level_prime_pow :
    ∀ (l N p L : ℕ) [Fact l.Prime] [NeZero N] [Fact p.Prime] (x : ZMod N), l ≠ 2 → Nat.Coprime l N → Nat.Coprime p (l * N) → 1 ≤ L →
        ∃ xb yb : Row (N * l ^ L), Ok xb yb ∧ Ok ((p : ZMod (N * l ^ L)) • xb) ((p : ZMod (N * l ^ L)) • yb) ∧
          Ok (up p (N * l ^ L) xb + tp p (N * l ^ L) ![1, 0]) (up p (N * l ^ L) yb + tp p (N * l ^ L) ![0, 1]) ∧
          (∀ i, ∃ j : ℤ, ixU l L N x i = toQ (N * l ^ L) ((p : ZMod (N * l ^ L)) • xb) i + j) ∧
          (∀ i, ∃ j : ℤ, ixV l L N i = toQ (N * l ^ L) ((p : ZMod (N * l ^ L)) • yb) i + j) ∧
          (∀ i, ∃ j : ℤ, ixUT l L N p x i = toQ (p * (N * l ^ L)) (up p (N * l ^ L) xb + tp p (N * l ^ L) ![1, 0]) i + j) ∧
          (∀ i, ∃ j : ℤ, ixVT l L N p i = toQ (p * (N * l ^ L)) (up p (N * l ^ L) yb + tp p (N * l ^ L) ![0, 1]) i + j) := by sorry
