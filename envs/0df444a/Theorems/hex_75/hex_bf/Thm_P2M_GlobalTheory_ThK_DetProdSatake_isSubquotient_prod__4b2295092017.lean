-- Prove2me | Theorems.hex_75.hex_bf.Thm_P2M_GlobalTheory_ThK_DetProdSatake_isSubquotient_prod__4b2295092017
-- name    : P2M_GlobalTheory_ThK_DetProdSatake_isSubquotient_prod__4b2295092017
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T07:37:41.014806+00:00
-- url     : https://prove2.me/theorems/75bf35fc-33fa-5c1f-89e6-0705c38b64be
-- title:
--   P2 M Global Theory Th K Det Prod Satake is Subquotient prod  4b2295092017: P2 M Global Theory Th K Det Prod Satake is Subquotient prod  4b2295092017
-- statement:
--   The P2 M Global Theory Th K Det Prod Satake is Subquotient prod  4b2295092017 construction uses the P2 M Global Theory Th K Det Prod Satake is Subquotient prod  4b2295092017 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetShalikaExcludesRatioGap.lean#L38-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetShalikaExcludesRatioGap.lean#L38-L54

import Mathlib
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDetProdConstAt
import Definitions.hex_e5.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_UnramifiedPrincipalSeriesIrreducibleStatement
import Definitions.hex_56.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsEquivProdIrrTw
import Definitions.hex_6c.hex_9b.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParIndJacPlacing
import Definitions.hex_ae.hex_2b.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EqOfHasValueAtInfinite
import Definitions.hex_d2.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetShalikaExcludesRatioGap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.DetProdSatake
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.ThK.DetProd ValuativeRel
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_GlobalTheory_ThK_DetProdSatake_isSubquotient_prod__4b2295092017 {x x' : ℕ} {χ₁ χ₂ : kˣ →* ℂˣ} {V : Type} [AddCommGroup V] [Module ℂ V]
    {π : Representation ℂ (GL (Fin (x + x')) k) V} (h : IsDetProdConst x x' χ₁ χ₂ π) :
    IsSubquotient π (prod₂ (detRep (Fin x) χ₁) (detRep (Fin x') χ₂)) := by sorry

alias «GlobalTheory».«ThK».«DetProdSatake».«isSubquotient_prod₂» := P2M_GlobalTheory_ThK_DetProdSatake_isSubquotient_prod__4b2295092017
