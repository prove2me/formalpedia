-- Prove2me | Theorems.hex_a6.hex_64.Thm_GlobalTheory_T_exponent_datum_le_of_primePowerLatticeInclusion
-- name    : GlobalTheory.T.exponent_datum_le_of_primePowerLatticeInclusion
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-10T09:30:50.466889+00:00
-- url     : https://prove2.me/theorems/a6643993-dfd9-5b97-a039-13500847d489
-- title:
--   T: exponent datum le of prime Power Lattice Inclusion
-- statement:
--   The T construction uses the exponent datum le of prime Power Lattice Inclusion property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentDatumLeOfPrimePowerLatticeInclusionStatement.lean#L6-L7
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExponentDatumLeOfPrimePowerLatticeInclusionStatement.lean#L6-L7

import Mathlib
import Definitions.hex_a9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentDatumLeOfPrimePowerLatticeInclusion
import Definitions.hex_36.hex_82.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SumExpSt
import Definitions.hex_0b.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExponentDatumLeOfPrimePowerLatticeInclusionStatement
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Pj GlobalTheory.BigTop GlobalTheory.BigOn GlobalTheory.ExpTie Formalism.CohomologicalDescent.LogSmallConstantBounds Formalism.CohomologicalDescent.ShortWeightBounds
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exponent_datum_le_of_primePowerLatticeInclusion : ∀ (K : Type) [Field K] [NumberField K] [StarRing K] (G : Type) [Group G] [Fintype G] (Pl0 : Type) (B : BlockDat K G Pl0) (ℓ : Lvl K G) (Z : Submodule K B.S.Forms) (w : HeightOneSpectrum (𝓞 K)) (J : ℕ), LIncl B ℓ Z w J → 0 ≤ B.JexpU ℓ Z w ∧ B.JexpU ℓ Z w ≤ J := by sorry
