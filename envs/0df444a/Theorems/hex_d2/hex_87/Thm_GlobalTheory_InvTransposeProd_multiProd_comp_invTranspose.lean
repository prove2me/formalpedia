-- Prove2me | Theorems.hex_d2.hex_87.Thm_GlobalTheory_InvTransposeProd_multiProd_comp_invTranspose
-- name    : GlobalTheory.InvTransposeProd.multiProd_comp_invTranspose
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:51:35.721386+00:00
-- url     : https://prove2.me/theorems/d287629b-5729-5ecb-8c12-92c0eb142e53
-- title:
--   Inv Transpose Prod: multi Prod comp inv Transpose
-- statement:
--   The Inv Transpose Prod construction uses the multi Prod comp inv Transpose property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiProdCompInvTranspose.lean#L131-L157
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/MultiProdCompInvTranspose.lean#L131-L157

import Definitions.hex_45.hex_c7.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__LanglandsDataDualGL_f447bb131475bfa6
import Definitions.hex_bb.hex_07.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__StandardCosocleGL_b40d423be58a90da
import Definitions.hex_eb.hex_85.Def_Development_AbelianVarietyTheory_PublishedTheorems_TwistedTraceFormula_GeometricLemmaFiltration
import Definitions.hex_9f.hex_f1.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__IrreducibleAdmissibleGL_69e19a0de021488a
import Definitions.hex_df.hex_63.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__StandardFunctorsFiniteLength_93eb2991d501e04b
import Definitions.hex_ee.hex_19.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsLevelCharacterAtConjugateSplitPlace
import Definitions.hex_10.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_NormalisedParabolicInductionReindexEquiv
import Definitions.hex_76.hex_19.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_NonemptyEquivMultiProdOne
import Definitions.hex_c8.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ProductRepresentationReorderEquivStatement
import Definitions.hex_43.hex_33.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MultiProdCompInvTranspose
import Theorems.hex_97.hex_17.Thm_GlobalTheory_SmGL_IsSmoothChar_comp

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL GlobalTheory.LocLanglands GlobalTheory.JHMult
noncomputable section
open GlobalTheory GlobalTheory.InvTransposeProd
open Matrix GlobalTheory.TypeTame
open scoped TensorProduct
variable {k : Type} [Field k] {h n : ℕ} {d : Fin h → ℕ}

theorem GlobalTheory.InvTransposeProd.multiProd_comp_invTranspose : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k] (h n : ℕ) (d : Fin h → ℕ) (e : (Σ a, Fin (d a)) ≃ Fin n) (e' : (Σ a, Fin (d (Fin.rev a))) ≃ Fin n) (X : Fin h → Type) [∀ a, AddCommGroup (X a)] [∀ a, Module ℂ (X a)] (π : ∀ a, Representation ℂ (GL (Fin (d a)) k) (X a)), (∀ a, IsSmooth (π a)) → Nonempty (Representation.Equiv ((multiProd e π).comp (GlobalTheory.TypeTame.invTranspose n)) (multiProd e' fun a => ((π (Fin.rev a)).comp (GlobalTheory.TypeTame.invTranspose (d (Fin.rev a))) : Representation ℂ (GL (Fin (d (Fin.rev a))) k) (X (Fin.rev a))))) := by sorry
