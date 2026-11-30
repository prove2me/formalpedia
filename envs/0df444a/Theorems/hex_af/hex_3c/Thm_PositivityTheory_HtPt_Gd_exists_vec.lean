-- Prove2me | Theorems.hex_af.hex_3c.Thm_PositivityTheory_HtPt_Gd_exists_vec
-- name    : PositivityTheory.HtPt.Gd.exists_vec
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T11:30:47.388952+00:00
-- url     : https://prove2.me/theorems/af3c2890-0af3-518a-9dca-dfe74765ef4f
-- title:
--   Gd: exists vec
-- statement:
--   The Gd construction uses the exists vec property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GdDual.lean#L103-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/HodgeTatePoints/GdDual.lean#L103-L107

import Definitions.hex_b8.hex_2b.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_TorusExtensionPairCorrectionEqValueQuotient
import Definitions.hex_26.hex_dd.Def_Development_AutomorphicSpectrum_Proofs_AlgebraProofs_RelatedPairsOrbitalTermEq
import Definitions.hex_c4.hex_03.Def_Development_WeilBound_CoreStatements_HodgeTatePoints_GdDual
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField GlobalTheory.CompanionTheory.Ar.HT
noncomputable section
open PositivityTheory PositivityTheory.HtPt PositivityTheory.HtPt.Gd
variable {C : Type} [Field C] {v : Valuation C NNReal} {O : Type} [CommRing O] [Algebra O C]
  [IsAlgClosed C] [CharZero C]
  {E : Type} [Field E] [NumberField E] {c : E ≃+* E} {κ : O} {N : ℕ}
  {V : Type} [AddCommGroup V] [Module C V] [Module O V] [IsScalarTower O C V]
  {Ω : Type} [AddCommGroup Ω] [Module C Ω] [Module O Ω] [IsScalarTower O C Ω]
omit [IsAlgClosed C] [CharZero C]

theorem PositivityTheory.HtPt.Gd.exists_vec (P : HTPoint C O c κ N V Ω) (g : P.T →ₗ[O] O) :
    ∃ w : V, ∀ y : P.T, P.e w y = algebraMap O C (g y) := by sorry
