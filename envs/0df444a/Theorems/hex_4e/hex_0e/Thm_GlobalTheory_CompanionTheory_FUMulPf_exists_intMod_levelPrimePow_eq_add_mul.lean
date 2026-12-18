-- Prove2me | Theorems.hex_4e.hex_0e.Thm_GlobalTheory_CompanionTheory_FUMulPf_exists_intMod_levelPrimePow_eq_add_mul
-- name    : GlobalTheory.CompanionTheory.FUMulPf.exists_intMod_levelPrimePow_eq_add_mul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:42:17.926357+00:00
-- url     : https://prove2.me/theorems/4e0e00cb-d555-58f8-9c20-ab05bb0bc64d
-- title:
--   FUMul Pf: exists int Mod level Prime Pow eq add mul
-- statement:
--   The FUMul Pf construction uses the exists int Mod level Prime Pow eq add mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteUnitaryMultiplication.lean#L435-L445
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteUnitaryMultiplication.lean#L435-L445

import Mathlib
import Definitions.hex_de.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchT
import Definitions.hex_85.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFactorization
import Definitions.hex_ff.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFacts
import Definitions.hex_a8.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VLtOneOfOrdLEqOne
import Definitions.hex_0a.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteUnitaryMultiplication
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Polynomial
open GlobalTheory.BCT GlobalTheory.UnitaryBC PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F.MT Formalism.UG
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FUMulPf
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {n : ℕ} {w : Pl E}

theorem GlobalTheory.CompanionTheory.FUMulPf.exists_intMod_levelPrimePow_eq_add_mul (hU : Unr E) (hw : ¬ IsSplitAt w) {b : GLw n w} (hb : IsWitt n w b)
    {ϖ : (w.adicCompletion E)ˣ} (hϖ : IsUnifAt ϖ) (l : Fin (n / 2) → ℤ) :
    ∃ s : UL n w, s.1 = b * tdiag ϖ (wexp n l) * b⁻¹ := by sorry
