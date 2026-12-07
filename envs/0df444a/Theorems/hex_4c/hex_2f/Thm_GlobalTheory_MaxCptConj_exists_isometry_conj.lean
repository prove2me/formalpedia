-- Prove2me | Theorems.hex_4c.hex_2f.Thm_GlobalTheory_MaxCptConj_exists_isometry_conj
-- name    : GlobalTheory.MaxCptConj.exists_isometry_conj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T03:22:01.566231+00:00
-- url     : https://prove2.me/theorems/4c2f197b-3df4-5a12-9d3e-43b2774f89e7
-- title:
--   Max Cpt Conj: exists isometry conj
-- statement:
--   The Max Cpt Conj construction uses the exists isometry conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxCompactConjugate.lean#L67-L132
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MaxCompactConjugate.lean#L67-L132

import Mathlib
import Definitions.hex_df.hex_e4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnipParLeUnipFlag
import Definitions.hex_86.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Foundations_ConstTermOnMulLeftOfNormalizer
import Definitions.hex_54.hex_df.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsSquareIntegrableIffMemL2
import Definitions.hex_7c.hex_fc.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__LanglandsSquareIntegrable_df33a606a46bb65f
import Definitions.hex_c5.hex_26.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MaxCompactConjugate
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField MeasureTheory Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut
open scoped TensorProduct
open GlobalTheory GlobalTheory.MaxCptConj
open scoped ComplexOrder MatrixOrder
variable {n : ℕ}

theorem GlobalTheory.MaxCptConj.exists_isometry_conj {P D : Matrix (Fin n) (Fin n) ℂ} (hP : P.PosDef) (hD : Dᴴ = D) (hDD : D * D = 1) :
    ∃ R : GL (Fin n) ℂ, R.1ᴴ * D * R.1 = D ∧ ∀ s, sᴴ * P * s = P → sᴴ * D * s = D →
      (R.1 * s * (R⁻¹).1)ᴴ * (R.1 * s * (R⁻¹).1) = 1 := by sorry
