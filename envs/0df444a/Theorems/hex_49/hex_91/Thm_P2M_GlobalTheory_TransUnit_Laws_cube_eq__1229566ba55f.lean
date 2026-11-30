-- Prove2me | Theorems.hex_49.hex_91.Thm_P2M_GlobalTheory_TransUnit_Laws_cube_eq__1229566ba55f
-- name    : P2M_GlobalTheory_TransUnit_Laws_cube_eq__1229566ba55f
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T07:34:33.140606+00:00
-- url     : https://prove2.me/theorems/49915de0-19ae-514a-bbce-d2ed123a27af
-- title:
--   P2 M Global Theory Trans Unit Laws cube eq  1229566ba55f: P2 M Global Theory Trans Unit Laws cube eq  1229566ba55f
-- statement:
--   The P2 M Global Theory Trans Unit Laws cube eq  1229566ba55f construction uses the P2 M Global Theory Trans Unit Laws cube eq  1229566ba55f property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/SymmetricLiftOrderSymmetryMultiplicativity.lean#L36-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/RingsOfIntegers/SymmetricLiftOrderSymmetryMultiplicativity.lean#L36-L39

import Mathlib
import Definitions.hex_bc.hex_cb.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SmallPointsSubstitutionAlgHomSinglePoint
import Definitions.hex_6c.hex_92.Def_Development_AbelianVarietyTheory_Proofs_CuspFormEvaluations_ExistsThetaGrpPullback
import Definitions.hex_15.hex_75.Def_Development_AbelianVarietyTheory_Proofs_RingsOfIntegers_SymmetricLiftOrderSymmetryMultiplicativity
import Theorems.hex_24.hex_76.Thm_Formalism_MainNotions_WeightFamilies_PacketAlongFamilyInClass_lam

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField IsLocalRing
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.MainNotions.ModuliIntegralCharts.H1
open ReciprocityTheory.ChartRestriction.G.Geo.Tor.Germ GlobalTheory.PtTie
open ReciprocityTheory.ChartRestriction.G.TB (dAct dLin)
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.PlaceInt
open GlobalTheory.TransUnit
open GlobalTheory GlobalTheory.TransUnit GlobalTheory.TransUnit.Laws
variable {Γ₀ Γ F U I : Type} [CommGroup Γ₀] [CommGroup Γ] [CommGroup F] [CommGroup U]

theorem P2M_GlobalTheory_TransUnit_Laws_cube_eq__1229566ba55f (b : Γ → F) (x y z : Γ) : cube b x y z = 1 * (lam b (x * y) z / (lam b x z * lam b y z)) := by sorry

alias «GlobalTheory».«TransUnit».«Laws».«cube_eq₁» := P2M_GlobalTheory_TransUnit_Laws_cube_eq__1229566ba55f
