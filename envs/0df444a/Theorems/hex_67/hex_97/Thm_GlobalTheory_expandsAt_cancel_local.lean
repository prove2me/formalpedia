-- Prove2me | Theorems.hex_67.hex_97.Thm_GlobalTheory_expandsAt_cancel_local
-- name    : GlobalTheory.expandsAt_cancel_local
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-08T17:51:18.858348+00:00
-- url     : https://prove2.me/theorems/67975e9a-b5ac-569b-8d3c-58b158c8208d
-- title:
--   Global Theory: expands At cancel local
-- statement:
--   The Global Theory construction uses the expands At cancel local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExpansionScaledSectionDivisibility.lean#L17-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExpansionScaledSectionDivisibility.lean#L17-L24

import Mathlib
import Definitions.hex_3f.hex_2a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_SvalUpSec
import Definitions.hex_a2.hex_49.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_ExistsDivOfExpandsAt
import Definitions.hex_9b.hex_cd.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_CstDvdOfCstMulEqZero
import Definitions.hex_fc.hex_3d.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_NuExtA
import Definitions.hex_c0.hex_1e.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_DiscreteValuationRings_ProdExpPf
import Definitions.hex_f9.hex_84.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_MemSpanCstOfCstMulEqZero
import Definitions.hex_95.hex_88.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExpansionScaledSectionDivisibility
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.DVR
open GlobalTheory.LN GlobalTheory.TorRef GlobalTheory.IntegralCombination
open scoped CategoryTheory.Obj
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory

theorem GlobalTheory.expandsAt_cancel_local : ∀ (R : Type) [CommRing R] [IsDomain R] [IsLocalRing R], IsNoetherianRing R →
    ∀ (D : DegData R (maximalIdeal R)) (A : PolAV (Sp (FractionRing R))) (G : Over (Sp R)) [GrpObj G] [IsCommMonObj G]
    (U : UnifPre (maximalIdeal R) D A G) (k : ℕ) (σ σ' : H0 U.LG.L k) (f f' : ∀ α, D.toPre.SecB k α) (r : R), r ≠ 0 →
    SecIsMul G.hom r σ' σ → (∀ α, SecIsMul D.toPre.P.A.hom r (f' α) (f α)) → (∀ e, U.ExpandsAt e k σ' f') →
    ∀ e, U.ExpandsAt e k σ f := by sorry
