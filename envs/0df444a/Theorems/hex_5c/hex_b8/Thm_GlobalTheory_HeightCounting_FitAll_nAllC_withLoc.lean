-- Prove2me | Theorems.hex_5c.hex_b8.Thm_GlobalTheory_HeightCounting_FitAll_nAllC_withLoc
-- name    : GlobalTheory.HeightCounting.FitAll.nAllC_withLoc
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-11T06:28:54.085517+00:00
-- url     : https://prove2.me/theorems/5cb82db3-b2fd-5605-9fea-4277a865222a
-- title:
--   Fit All: n All C with Loc
-- statement:
--   The Fit All construction uses the n All C with Loc property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NAllCWithLoc.lean#L12-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/NAllCWithLoc.lean#L12-L48

import Mathlib
import Definitions.hex_d4.hex_99.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_RootsOfUnityRingLeWittIntegers
import Definitions.hex_f5.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_GalTiedWithLoc
import Definitions.hex_b5.hex_65.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NTiedLocTiedOfBuilt
import Definitions.hex_a4.hex_5e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_CharpolyFinOne
import Definitions.hex_f2.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_TypesOpenWithLoc
import Definitions.hex_0d.hex_5f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsTwistedOpenExponentStatement
import Definitions.hex_d3.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NAllCWithLoc
import Theorems.hex_68.hex_a6.Thm_Formalism_MainNotions_LemmaBAlt_B2_Dat_low
import Theorems.hex_9b.hex_5e.Thm_GlobalTheory_NormSum_Denom_InCodiff_gal
import Theorems.hex_c5.hex_4c.Thm_GlobalTheory_Pst_NoLog_IsLogP_gal

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.ConjugateSelfDual ReciprocityTheory.Gal ReciprocityTheory.Aut Formalism.AUTREP Formalism.L2 Formalism.L2.Host Formalism.L2.NT Formalism.IndefR.NX GlobalTheory.HeightCounting NumberField IsDedekindDomain Polynomial
open GlobalTheory GlobalTheory.HeightCounting GlobalTheory.HeightCounting.FitAll

theorem GlobalTheory.HeightCounting.FitAll.nAllC_withLoc : ∀ (hL : GlobalTheory.Published.LocalLanglandsGL), LpCmp hL → CgCmp hL → ∀ (D' : D7) (b : NBuilt hL D') (fr : OmFrame b.D), fr.jE = b.jE → (PhtOn b.A.wd fr fun _ _ _ _ => True) → Elem b.D → GlobalTheory.RowTie.ChebSplit b.D.nd → lowPr b.D ⊆ b.low → ∃ a : NAllC (withLoc b.L) (chL b.L b.C), (⟨a.cf, a.tp⟩ : Σ c : CharFrame (withLoc b.L), TupTied (withLoc b.L) c (chL b.L b.C)) = ⟨cfL b.L b.cf, tpL b.L b.tp⟩ ∧ a.gal.fr.jE = b.jE ∧ a.gal.mt = mtL b.L b.M ∧ ExpRel b.L b.Bs.exp a.exp ∧ Nonempty (NCharTied (withLoc b.L) (cfL b.L b.cf) (chL b.L b.C) (tpL b.L b.tp)) ∧ NGalChrTied (withLoc b.L) (cfL b.L b.cf) (chL b.L b.C) (tpL b.L b.tp) ∧ ∀ F : RowFrame (withLoc b.L), F.rep = b.rep → RowLocTied (withLoc b.L) a.gal.lp F := by sorry
