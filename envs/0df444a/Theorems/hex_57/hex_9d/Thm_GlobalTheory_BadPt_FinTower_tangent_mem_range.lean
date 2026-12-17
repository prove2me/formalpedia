-- Prove2me | Theorems.hex_57.hex_9d.Thm_GlobalTheory_BadPt_FinTower_tangent_mem_range
-- name    : GlobalTheory.BadPt.FinTower.tangent_mem_range
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T10:34:58.825535+00:00
-- url     : https://prove2.me/theorems/579d7017-56aa-5301-ac55-ea3fd4ee567e
-- title:
--   Fin Tower: tangent mem range
-- statement:
--   The Fin Tower construction uses the tangent mem range property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdivisibleTowerBaseChangeMapExists.lean#L154-L176
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PdivisibleTowerBaseChangeMapExists.lean#L154-L176

import Mathlib
import Definitions.hex_b4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HasLatticesComplete
import Definitions.hex_0b.hex_46.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RigOfOmegaInjectiveOfEqZero
import Definitions.hex_4b.hex_87.Def_Development_AbelianVarietyTheory_Proofs_UnitaryExistence_ExistsIsLieBasisBaseChange
import Definitions.hex_fd.hex_e9.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_ChartPullbacks_UniversalCharts_ChartLawPf
import Definitions.hex_f4.hex_28.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PdivisibleTowerBaseChangeMapExists
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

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
open CategoryTheory AlgebraicGeometry Limits MonoidalCategory CartesianMonoidalCategory MonObj TensorProduct
open Coalgebra Bialgebra WithConv
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.DeRham GlobalTheory.PDiv GlobalTheory.PDivGroup
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory GlobalTheory.BadPt
variable {p : ℕ} {R K : Type} [CommRing R] [CommRing K] [Algebra R K] {G : Over (Sp R)} [GrpObj G]
  {A : Over (Sp K)} [GrpObj A] {φ : A.left ⟶ G.left} {Γ : PDivGroup p R} (s : FinTower Γ G)
  (h : IsGrpPullback A G (spMap (algebraMap R K)) φ)
variable {𝒜 : PDivGroup p K} (t : 𝒜.TorsionTower A)

theorem GlobalTheory.BadPt.FinTower.tangent_mem_range [IsLocalRing R] [IsCommMonObj G] (hs : Smooth G.hom) (hp : (p : R) = 0)
    {w : epsR K ⟶ A} (hw : IsTangent w) : w ∈ MonoidHom.mrange (s.fibrePts h 1 (DualNumber K)) := by sorry
