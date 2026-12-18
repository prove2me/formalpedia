-- Prove2me | Theorems.hex_7b.hex_a8.Thm_GlobalTheory_CompanionTheory_MatchUnit_ctMu_lone
-- name    : GlobalTheory.CompanionTheory.MatchUnit.ctMu_lone
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:32:46.180348+00:00
-- url     : https://prove2.me/theorems/7ba80110-a30f-50fa-9a45-3e4092a464d6
-- title:
--   Match Unit: ct Mu lone
-- statement:
--   The Match Unit construction uses the ct Mu lone property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatchingUnitOf.lean#L141-L161
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MatchingUnitOf.lean#L141-L161

import Mathlib
import Definitions.hex_55.hex_f6.Def_Development_WeilBound_RepresentationTheoryGL_ArchimedeanBaseChange_ArchimedeanBaseChangeProof_SatakeExponents_UniformizerValuations_LeviMatchingWords_MatchLM
import Definitions.hex_dd.hex_58.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_SphericalOneOfLocalAlgebra
import Definitions.hex_d3.hex_26.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_FiniteSphNe
import Definitions.hex_1f.hex_84.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HeckeCosetSumCompact
import Definitions.hex_4d.hex_d0.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_LevelFamInf
import Definitions.hex_fb.hex_7b.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_ConstantTermHeckeFormula
import Definitions.hex_42.hex_63.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_HasCompactSupportTj
import Definitions.hex_70.hex_09.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MatchingUnitOf
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_91.hex_5f.Thm_GlobalTheory_PlaceModelSum_IsOrthSum_idem
import Theorems.hex_d6.hex_18.Thm_GlobalTheory_UnitaryHeckeBaseChange_IsIndicator_idem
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
open NumberField IsDedekindDomain Matrix Filter
open GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT GlobalTheory.LFun PositivityTheory.Rg.BcB.F.F5 PositivityTheory.Rg.BcB.F.Eig PositivityTheory.Rg.BcB.G8 PositivityTheory.Rg.BcN.F2 PositivityTheory.Rg.BcB.F.Tail PositivityTheory.Rg.Bc.ArchbcB.B PositivityTheory.Rg.BcB.F
open PositivityTheory.Rg.BcB.F.U (lpow lone)
open scoped Classical
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.MatchUnit
variable {E : Type} [Field E] [NumberField E] [IsCMField E]
variable {n : ℕ}

theorem GlobalTheory.CompanionTheory.MatchUnit.ctMu_lone {a b : ℕ} (h : a + b = n) {w : Pl E} (hU : UL n w = ⊤) (μ : (w.adicCompletion E)ˣ →* ℂˣ)
    (hμ : ∀ u : (w.adicCompletion E)ˣ, ordL (u : w.adicCompletion E) = 0 → μ u = 1) :
    ctMu h w μ (lone (KL n w)) = idem (K2 a b w) := by sorry
