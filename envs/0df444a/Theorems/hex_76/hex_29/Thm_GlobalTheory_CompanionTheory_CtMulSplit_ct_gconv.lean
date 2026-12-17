-- Prove2me | Theorems.hex_76.hex_29.Thm_GlobalTheory_CompanionTheory_CtMulSplit_ct_gconv
-- name    : GlobalTheory.CompanionTheory.CtMulSplit.ct_gconv
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:44:52.347761+00:00
-- url     : https://prove2.me/theorems/76292575-f097-53c6-9b73-107d5eac48e2
-- title:
--   Ct Mul Split: ct gconv
-- statement:
--   The Ct Mul Split construction uses the ct gconv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermMultiplicative.lean#L226-L246
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/ConstantTermMultiplicative.lean#L226-L246

import Mathlib
import Definitions.hex_de.hex_f0.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_MatchT
import Definitions.hex_e5.hex_a2.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_UnitaryLevelSubgroupProperties
import Definitions.hex_b5.hex_ea.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HintConstMulSum
import Definitions.hex_2a.hex_cb.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermConvolutionHeckeStatement
import Definitions.hex_a3.hex_a5.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermMultiplicative
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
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
open NumberField IsDedekindDomain Matrix Polynomial Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT PositivityTheory.Rg.BcN.F2
open PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F.MT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.CtMulSplit
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CompanionTheory.CtMulSplit.ct_gconv {n a b : ℕ} (h : a + b = n) (w : Pl E) {f₁ f₂ : GLw n w → ℂ}
    (h₁ : IsHk (GlobalTheory.LFun.KGL w n) f₁) (h₂ : IsHk (GlobalTheory.LFun.KGL w n) f₂) (m : GLw a w × GLw b w) :
    ct h w (gconv f₁ f₂) m = mconv (ct h w f₁) (ct h w f₂) m := by sorry
