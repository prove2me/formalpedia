-- Prove2me | Theorems.hex_67.hex_cc.Thm_GlobalTheory_HeckeDual_card_dual_ker
-- name    : GlobalTheory.HeckeDual.card_dual_ker
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T02:11:12.831612+00:00
-- url     : https://prove2.me/theorems/67cc339e-0576-54f0-914e-b26906ef5fa9
-- title:
--   Hecke Dual: card dual ker
-- statement:
--   The Hecke Dual construction uses the card dual ker property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/CardEqMapMulKer.lean#L29-L67
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/ModuliProofs/CardEqMapMulKer.lean#L29-L67

import Mathlib
import Definitions.hex_58.hex_d6.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_HeckeKer
import Definitions.hex_b4.hex_ee.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ThetaUnifAV
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_bd.hex_b9.Def_Development_AbelianVarietyTheory_Definitions_ModuliSpaces_KerScheme
import Definitions.hex_7d.hex_63.Def_Development_AbelianVarietyTheory_Counterexamples_ModuliSurvey_HeckeKerZero
import Definitions.hex_08.hex_6e.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_ExistsGenMovePow
import Definitions.hex_6b.hex_ce.Def_Development_AbelianVarietyTheory_Proofs_UniformizationProofs_AllUniformizationLawsHold
import Definitions.hex_1f.hex_3d.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_CardEqMapMulKer
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open scoped CategoryTheory.Obj
open GlobalTheory.HkFam
noncomputable section
open GlobalTheory GlobalTheory.HeckeDual
open GlobalTheory.HeckeKerModel

theorem GlobalTheory.HeckeDual.card_dual_ker {Q Q' : Type} [CommGroup Q] [CommGroup Q'] (f : Q →* Q') (g : Q' →* Q) (p N : ℕ)
    (hf : Function.Surjective f) (hg : ∀ x, g (f x) = x ^ p ^ 2) (hN : N ≠ 0)
    (h1 : Nat.card (powMonoidHom p : Q →* Q).ker = N) (h2 : Nat.card (powMonoidHom (p ^ 2) : Q →* Q).ker = N ^ 2)
    (h3 : Nat.card f.ker = N) (hdiv : ∀ x : Q, x ^ p = 1 → ∃ y, y ^ p = x) :
    Nat.card g.ker = N ∧ Nat.card (g.ker ⊓ (powMonoidHom p : Q' →* Q').ker : Subgroup Q') =
      Nat.card (f.ker ⊓ (powMonoidHom p : Q →* Q).ker : Subgroup Q) := by sorry
