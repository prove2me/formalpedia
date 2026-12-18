-- Prove2me | Theorems.hex_50.hex_30.Thm_P2M_UpperTheory_TNZ_ProductIrreducible__exists_det_eq_64e7211c53ba
-- name    : P2M_UpperTheory_TNZ_ProductIrreducible__exists_det_eq_64e7211c53ba
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-18T10:34:23.157316+00:00
-- url     : https://prove2.me/theorems/50305e99-059a-5534-b6e2-76cb1ceebaf5
-- title:
--   P2 M Upper Theory TNZ Product Irreducible  exists det eq 64e7211c53ba: P2 M Upper Theory TNZ Product Irreducible  exists det eq 64e7211c53ba
-- statement:
--   The P2 M Upper Theory TNZ Product Irreducible  exists det eq 64e7211c53ba construction uses the P2 M Upper Theory TNZ Product Irreducible  exists det eq 64e7211c53ba property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/ProductIrreducible2.lean#L17-L22
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/PositivityTheory/AutomorphicForms/PublishedInputs/NonzeroTypes/ProductIrreducible2.lean#L17-L22

import Mathlib
import Definitions.hex_af.hex_44.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ScalarOnInertiaProp
import Definitions.hex_f2.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_HasSupportOfIsSubquotientProdIrr
import Definitions.hex_07.hex_45.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_IsIrreducibleIffOfLinearEquiv
import Definitions.hex_30.hex_a6.Def_PositivityTheory_AutomorphicForms_PublishedInputs_NonzeroTypes_ProductIrreducible2
import Theorems.hex_5f.hex_33.Thm_Formalism_HermitianLattices_Ext_L3_HU_Ent_det
import Theorems.hex_98.hex_c6.Thm_GlobalTheory_GLp_ParInd_InQ_det
import Theorems.hex_fe.hex_fb.Thm_GlobalTheory_LocalQuad_HermClass_Congr_det

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open ValuativeRel Matrix
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.LocGL
open UpperTheory UpperTheory.TNZ UpperTheory.TNZ.ProductIrreducible₂
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]
omit [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem P2M_UpperTheory_TNZ_ProductIrreducible__exists_det_eq_64e7211c53ba (u : kˣ) : ∃ g : GL (Fin 1) k, GeneralLinearGroup.det g = u := by sorry

alias «UpperTheory».«TNZ».«ProductIrreducible₂».«exists_det_eq» := P2M_UpperTheory_TNZ_ProductIrreducible__exists_det_eq_64e7211c53ba
