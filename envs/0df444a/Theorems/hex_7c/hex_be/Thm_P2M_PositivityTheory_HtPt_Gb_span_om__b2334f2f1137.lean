-- Prove2me | Theorems.hex_7c.hex_be.Thm_P2M_PositivityTheory_HtPt_Gb_span_om__b2334f2f1137
-- name    : P2M_PositivityTheory_HtPt_Gb_span_om__b2334f2f1137
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T10:46:33.010152+00:00
-- url     : https://prove2.me/theorems/7cbe4305-1819-59e6-8078-3357e2f77f9c
-- title:
--   P2 M Positivity Theory Ht Pt Gb span om  b2334f2f1137: P2 M Positivity Theory Ht Pt Gb span om  b2334f2f1137
-- statement:
--   The P2 M Positivity Theory Ht Pt Gb span om  b2334f2f1137 construction uses the P2 M Positivity Theory Ht Pt Gb span om  b2334f2f1137 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GeneratesDiffMap.lean#L32-L98
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GeneratesDiffMap.lean#L32-L98

import Definitions.hex_09.hex_d5.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_LeadMinor
import Definitions.hex_7f.hex_34.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_DifferentGeneratorDualIntegral
import Definitions.hex_ea.hex_d2.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GeneratesDiffMap
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gb
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT TensorProduct
variable {A K : Type} [CommRing A] [Field K] [Algebra A K] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {p R N : ℕ}
  {Ω : Type} [AddCommGroup Ω] [Module K Ω] [Module A Ω] [IsScalarTower A K Ω]
  {D : HTChart A K c p R N Ω}
  {C O : Type} [Field C] [CommRing O] [Algebra O C] {κ' : O}
  {V Ω' : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
  [AddCommGroup Ω'] [Module C Ω'] [Module O Ω'] [IsScalarTower O C Ω']
  {φ : A →+* O} {P : HTPoint C O c κ' N V Ω'} {ι : D.om →ₛₗ[φ] Ω'}

theorem P2M_PositivityTheory_HtPt_Gb_span_om__b2334f2f1137 (hred : D.ReducesTo φ P ι) (hκ : κ' ∣ (p : O) ^ R) :
    Submodule.span O (ι '' {x : D.om | (x : Ω) ∈ D.om'}) = P.om' := by sorry

alias «PositivityTheory».«HtPt».«Gb».«span_om'» := P2M_PositivityTheory_HtPt_Gb_span_om__b2334f2f1137
