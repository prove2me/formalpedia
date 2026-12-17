-- Prove2me | Theorems.hex_9d.hex_7b.Thm_GlobalTheory_CompanionTheory_FUMulPf_conj_apply
-- name    : GlobalTheory.CompanionTheory.FUMulPf.conj_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:12:23.530719+00:00
-- url     : https://prove2.me/theorems/9d7b60f9-fa9f-5cd4-a401-5f5e71bb3738
-- title:
--   FUMul Pf: conj apply
-- statement:
--   The FUMul Pf construction uses the conj apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteUnitaryMultiplication.lean#L225-L230
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/FiniteUnitaryMultiplication.lean#L225-L230

import Mathlib
import Definitions.hex_de.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchT
import Definitions.hex_85.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFactorization
import Definitions.hex_ff.hex_0a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryIwahoriFacts
import Definitions.hex_a8.hex_67.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_VLtOneOfOrdLEqOne
import Definitions.hex_0a.hex_df.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteUnitaryMultiplication
import Theorems.hex_88.hex_00.Thm_Formalism_DoubleCosetMeasures_P_Phase_conj_apply
import Theorems.hex_de.hex_77.Thm_Formalism_FourierDecayAlt_P_B4_conj_apply
import Theorems.hex_62.hex_71.Thm_Formalism_MainNotions_S_Pv_Frames_conj_apply
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_76.hex_97.Thm_GlobalTheory_NTr_conj_apply
import Theorems.hex_31.hex_38.Thm_GlobalTheory_StepData_LatFrame_conj_apply
import Theorems.hex_e0.hex_41.Thm_GroundTheory_Automorphic_conj_apply
import Theorems.hex_fa.hex_0f.Thm_P2M_Formalism_BasicNotions_Examples__LocF_isLocalField_abf02d17db6b
import Theorems.hex_21.hex_7f.Thm_PI_LowUniSplit_conj_apply
import Theorems.hex_04.hex_49.Thm_ReciprocityTheory_ChartRestriction_DS_Xi_XI_conj_apply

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

theorem GlobalTheory.CompanionTheory.FUMulPf.conj_apply (ϖ : (w.adicCompletion E)ˣ) (a c : Fin n → ℤ) (g : GLw n w) (i j : Fin n) :
    (tdiag ϖ a * g * tdiag ϖ c).val i j =
      ((ϖ ^ (a i + c j) : (w.adicCompletion E)ˣ) : w.adicCompletion E) * g.val i j := by sorry
