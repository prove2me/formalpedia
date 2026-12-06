-- Prove2me | Theorems.hex_4d.hex_3d.Thm_GlobalTheory_LevMoveFibre_alg
-- name    : GlobalTheory.LevMoveFibre.alg
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-05T19:02:00.717529+00:00
-- url     : https://prove2.me/theorems/4d3d2b2b-f690-585f-8652-02b755153e5e
-- title:
--   Lev Move Fibre: alg
-- statement:
--   The Lev Move Fibre construction uses the alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteOrderFibreAutAtLevelMoveFixedPoint.lean#L20-L48
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFiniteOrderFibreAutAtLevelMoveFixedPoint.lean#L20-L48

import Mathlib
import Definitions.hex_f4.hex_31.Def_Development_AbelianVarietyTheory_Definitions_Divisors_EigLatLe
import Definitions.hex_ca.hex_b5.Def_Formalism_LocalToGlobal_ProjectiveLattices_LiftLaSpec
import Definitions.hex_80.hex_d5.Def_Formalism_LocalToGlobal_ProjectiveLattices_IsLevMove
import Definitions.hex_42.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_PushInvertibleIffOfIsReduced
import Definitions.hex_05.hex_45.Def_Development_AbelianVarietyTheory_Proofs_CubicalLineBundles_ExistsPatOfObj
import Definitions.hex_2a.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_ThetaShiftProofs_ThetaGeneratorEqRootOfUnityMul
import Definitions.hex_5a.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_LawsFieldsSeparately
import Definitions.hex_96.hex_94.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCRing
import Definitions.hex_db.hex_7c.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabComp
import Definitions.hex_9f.hex_a6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_SabMapCubical
import Definitions.hex_ce.hex_b7.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_PullCub
import Definitions.hex_d6.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFiniteOrderFibreAutAtLevelMoveFixedPoint
import Theorems.hex_75.hex_4b.Thm_GlobalTheory_WCub_alg

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory NumberField IsDedekindDomain Module Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.DualWeyl GlobalTheory.AllWt GlobalTheory.FlatLine GlobalTheory.CompHt GlobalTheory.DefPt ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD
open scoped Matrix Classical
open AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.LevMoveFibre

theorem GlobalTheory.LevMoveFibre.alg {R : Type} [CommRing R] {La : Type} [AddCommGroup La] [Module R La] {Q : Type} [Group Q]
    (Mb Mc : Ideal R) (M : ℕ) (hcop : Mb ⊔ Mc = ⊤) (hMb : (M : R) ∈ Mb) (hMc : (M : R) ∈ Mc)
    (act : R → Q → Q) (ev evM : La → Q) (hadd : ∀ a b, ev (a + b) = ev a * ev b)
    (hker : ∀ a ∈ Mb • (⊤ : Submodule R La), ev a = 1) (hag : ∀ a ∈ Mc • (⊤ : Submodule R La), ev a = evM a)
    (Ilin : ∀ (c : R) a, evM (c • a) = act c (evM a)) (Iker : ∀ a, evM a = 1 ↔ ∃ b, a = M • b)
    (Ionto : ∀ q : Q, q ^ M = 1 ↔ ∃ a, evM a = q) (hpow : ∀ q, act (M : R) q = q ^ M) :
    (∀ c a, ev (c • a) = act c (ev a)) ∧ (∀ a, ev a = 1 ↔ a ∈ Mb • (⊤ : Submodule R La)) ∧
      (∀ q, (∀ c ∈ Mb, act c q = 1) → ∃ a, ev a = q) := by sorry
