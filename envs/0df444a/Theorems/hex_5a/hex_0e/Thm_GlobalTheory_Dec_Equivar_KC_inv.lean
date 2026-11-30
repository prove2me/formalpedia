-- Prove2me | Theorems.hex_5a.hex_0e.Thm_GlobalTheory_Dec_Equivar_KC_inv
-- name    : GlobalTheory.Dec.Equivar.KC_inv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T22:42:45.133233+00:00
-- url     : https://prove2.me/theorems/5a0eb2d6-0ee5-5a69-a726-bf3aa0895b1d
-- title:
--   Equivar: KC inv
-- statement:
--   The Equivar construction uses the KC inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PsiComplexifiedKEquivariance.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/PsiComplexifiedKEquivariance.lean#L29-L34

import Mathlib
import Definitions.hex_2b.hex_e2.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InnerRepK
import Definitions.hex_8e.hex_36.Def_Formalism_RealPlaceAnalysis_RealPlaceTaylor_HalfSumRootsStandard
import Definitions.hex_b3.hex_80.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ProdPartialZpow
import Definitions.hex_50.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PhiPositiveDefiniteCholeskyFormula
import Definitions.hex_02.hex_f3.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaDecompComplexifiedMaxCompact
import Definitions.hex_27.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaInt
import Definitions.hex_c1.hex_a9.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_PsiComplexifiedKEquivariance
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Matrix Finset Formalism.MainNotions.S Formalism.REAL Formalism.QuantumDeterminants GlobalTheory.Count GlobalTheory.Dec
open scoped InnerProductSpace ComplexOrder
noncomputable section
open GlobalTheory GlobalTheory.Dec GlobalTheory.Dec.Equivar
variable {n : ℕ}

theorem GlobalTheory.Dec.Equivar.KC_inv {ε : Fin n → Bool} {a : Matrix (Fin n) (Fin n) ℂ} (ha : a ∈ KC ε) : a⁻¹ ∈ KC ε := by sorry
