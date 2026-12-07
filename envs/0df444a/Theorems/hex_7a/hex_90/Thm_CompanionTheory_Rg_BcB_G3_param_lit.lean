-- Prove2me | Theorems.hex_7a.hex_90.Thm_CompanionTheory_Rg_BcB_G3_param_lit
-- name    : CompanionTheory.Rg.BcB.G3.param_lit
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T08:55:38.523943+00:00
-- url     : https://prove2.me/theorems/7a901835-b218-54f7-a9f7-8cc91274fd32
-- title:
--   G3: param lit
-- statement:
--   The G3 construction uses the param lit property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/BaseChange/ArchimedeanBaseChange/TensorCompletions/SkewFieldFrames/CountLit.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/CompanionTheory/RealGroups/BaseChange/ArchimedeanBaseChange/TensorCompletions/SkewFieldFrames/CountLit.lean#L21-L24

import Definitions.hex_71.hex_36.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PParamL
import Definitions.hex_07.hex_90.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PSkewEx
import Definitions.hex_e0.hex_d7.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PStruct
import Definitions.hex_ba.hex_e1.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PFactorField
import Definitions.hex_cc.hex_3c.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PQuadField
import Definitions.hex_37.hex_b0.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PLocDict
import Definitions.hex_d2.hex_b0.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PClsNorm
import Definitions.hex_d4.hex_0b.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PClsOnto
import Definitions.hex_00.hex_0b.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PClsEq
import Definitions.hex_25.hex_a6.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PBaseFrame
import Definitions.hex_71.hex_f5.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PInertBase
import Definitions.hex_54.hex_01.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PSplitSq
import Definitions.hex_32.hex_98.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PTensorCompl
import Definitions.hex_ae.hex_d0.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_PLocGood
import Definitions.hex_81.hex_85.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_Count1Pf
import Definitions.hex_12.hex_c1.Def_CompanionTheory_RealGroups_BaseChange_ArchimedeanBaseChange_TensorCompletions_SkewFieldFrames_CountLit
import Theorems.hex_3d.hex_dc.Thm_GlobalTheory_CuspRep_CG_HasSat_card
import Theorems.hex_d0.hex_89.Thm_GlobalTheory_LFun_HasParamOff_card
import Theorems.hex_13.hex_f4.Thm_GlobalTheory_LFun_HasSatGL_card

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
open CompanionTheory CompanionTheory.Rg CompanionTheory.Rg.BcB CompanionTheory.Rg.BcB.G3

theorem CompanionTheory.Rg.BcB.G3.param_lit : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E], Unr E → ∀ (n : ℕ) (S : Set (Pl E)), IsSection S → ∀ P ∈ Ell E n, ∀ y : ∀ w : Pl E, GLw n w, (∀ w, (nrmL n w (y w)).val.charpoly = atPl w P) → (∀ᶠ w in cofinite, y w ∈ GlobalTheory.LFun.KGL w n) → ∃ (ι : Type) (_ : Fintype ι) (K L : ι → Type) (_ : ∀ i, Field (K i)) (_ : ∀ i, NumberField (K i)) (_ : ∀ i, Field (L i)) (_ : ∀ i, NumberField (L i)) (_ : ∀ i, Algebra (K i) (L i)) (_ : ∀ i, Algebra.IsQuadraticExtension (K i) (L i)) (x : ∀ i, GlobalTheory.QuadSymbol.FinFam (K i)), Fintype.card ι = nfac P ∧ (∀ i, NumberField.IsTotallyReal (K i)) ∧ (∀ i, NumberField.IsTotallyComplex (L i)) ∧ (∀ i, GlobalTheory.QuadSymbol.AlmostNorm (K i) (L i) (x i)) ∧ ∑ i, Fintype.card (InfinitePlace (K i)) = n * Fintype.card (InfinitePlace E) ∧ Nonempty ({c : TwCl (thE E n) // (c.rep * thE E n c.rep).val.charpoly = P ∧ ∀ w ∈ S, ∃ g, locEl n w c.rep = g⁻¹ * y w * thL n w g} ≃ ∀ i, {q : (K i)ˣ ⧸ GlobalTheory.QuadSymbol.globalNorms (K i) (L i) // ∃ t : (K i)ˣ, q = QuotientGroup.mk t ∧ ∀ u, x i u / GlobalTheory.QuadSymbol.finDiag (K i) t u ∈ GlobalTheory.QuadSymbol.normGroup (K i) (L i) (u.adicCompletion (K i))}) := by sorry
