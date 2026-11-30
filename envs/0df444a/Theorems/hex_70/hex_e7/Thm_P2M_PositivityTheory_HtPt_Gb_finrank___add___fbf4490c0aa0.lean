-- Prove2me | Theorems.hex_70.hex_e7.Thm_P2M_PositivityTheory_HtPt_Gb_finrank___add___fbf4490c0aa0
-- name    : P2M_PositivityTheory_HtPt_Gb_finrank___add___fbf4490c0aa0
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T09:04:40.11942+00:00
-- url     : https://prove2.me/theorems/70e7daff-9312-5a5c-b599-999da4641daf
-- title:
--   P2 M Positivity Theory Ht Pt Gb finrank   add   fbf4490c0aa0: P2 M Positivity Theory Ht Pt Gb finrank   add   fbf4490c0aa0
-- statement:
--   The P2 M Positivity Theory Ht Pt Gb finrank   add   fbf4490c0aa0 construction uses the P2 M Positivity Theory Ht Pt Gb finrank   add   fbf4490c0aa0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FinrankWAddConj.lean#L131-L137
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/FinrankWAddConj.lean#L131-L137

import Definitions.hex_c1.hex_ee.Def_Development_AutomorphicSpectrum_Definitions_CommutativeAlgebra_OmStable
import Definitions.hex_97.hex_40.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_TwoMulFinrank
import Definitions.hex_7d.hex_f0.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsTotallyRealEvenNegPlacesLocalNorm
import Definitions.hex_1e.hex_3b.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_ExistsDiffGenerator
import Definitions.hex_79.hex_fa.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_EigSubEqDifferentSmulEigQuot
import Definitions.hex_bc.hex_39.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_FinrankWAddConj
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
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT
variable {C O : Type} [Field C] [CommRing O] [Algebra O C] {E : Type} [Field E] [NumberField E]
  {c : E ≃+* E} {κ : O} {N : ℕ}
  {V Ω : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
  [AddCommGroup Ω] [Module C Ω] [Module O Ω] [IsScalarTower O C Ω]
  (P : HTPoint C O c κ N V Ω)

theorem P2M_PositivityTheory_HtPt_Gb_finrank___add___fbf4490c0aa0 [CharZero C] {v : Valuation C NNReal} (hv : v.Integers O)
    (hc : ∀ x, c (c x) = x) (σ : E →+* C) :
    finrank C (P.Ωsp σ) + finrank C (P.Ωsp (σ.comp c.toRingHom)) = N := by sorry

alias «PositivityTheory».«HtPt».«Gb».«finrank_Ω_add_Ω» := P2M_PositivityTheory_HtPt_Gb_finrank___add___fbf4490c0aa0
