-- Prove2me | Theorems.hex_8e.hex_40.Thm_GlobalTheory_QuotientH2Count_h2_twist_card_of_zmod
-- name    : GlobalTheory.QuotientH2Count.h2_twist_card_of_zmod
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-27T13:02:20.280832+00:00
-- url     : https://prove2.me/theorems/8e4073a5-8ed5-4de9-b61d-3287760a3c60
-- title:
--   Quotient H2 Count: h2 twist card of zmod
-- statement:
--   The Quotient H2 Count construction uses the h2 twist card of zmod property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/H2QuotientFiniteCard.lean#L23-L51
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/H2QuotientFiniteCard.lean#L23-L51

import Mathlib
import Definitions.hex_ed.hex_ca.Def_ReciprocityTheory_ReductiveGroups_TraceFormulas_LatDefs
import Definitions.hex_22.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_BijectiveOfRetract
import Definitions.hex_f6.hex_44.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ContinuousCyclotomicCharacterLocalGaloisStatement
import Definitions.hex_c4.hex_39.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardH2LeCardLocalStatement
import Definitions.hex_4d.hex_cf.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_QuotPowMaximalIdealDiscreteFiniteStatement
import Definitions.hex_46.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CardH2EqSameActionStatement
import Definitions.hex_f7.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_NatCardH2CompEquivStatement
import Definitions.hex_86.hex_d6.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_H2QuotientFiniteCard
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ReciprocityTheory.Gal Formalism.RepresentationBoundsCohomology.LOC ReciprocityTheory.ChartRestriction.T2 GlobalTheory.FunctorialityH2
open GlobalTheory GlobalTheory.QuotientH2Count

theorem GlobalTheory.QuotientH2Count.h2_twist_card_of_zmod {p : ℕ} [Fact p.Prime] {K : IntermediateField ℚ_[p] (PadicAlgCl p)}
    {O : Type} [CommRing O] {G : Type} [Group G] [TopologicalSpace G]
    (hTD : Formalism.GaloisCohomology.LocalTateDualityK) (hK : FiniteDimensional ℚ_[p] K) (i : G ≃ₜ* GK p K)
    (ε : G →* Oˣ) (M : Type) [AddCommGroup M] [Module O M] [TopologicalSpace M]
    [DiscreteTopology M] [Finite M] [IsTopologicalAddGroup M] [ContinuousConstSMul O M]
    (r : ℕ) [Module (ZMod (p ^ r)) M] (hr : 0 < r)
    (hc : Continuous fun q : G × M => ((ε q.1 : Oˣ) : O) • q.2) :
    Finite (H2 (twist ε M)) ∧ Nat.card (H2 (twist ε M)) ≤ Nat.card M := by sorry
