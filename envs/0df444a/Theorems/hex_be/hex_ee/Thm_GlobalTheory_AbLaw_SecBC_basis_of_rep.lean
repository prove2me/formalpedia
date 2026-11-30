-- Prove2me | Theorems.hex_be.hex_ee.Thm_GlobalTheory_AbLaw_SecBC_basis_of_rep
-- name    : GlobalTheory.AbLaw.SecBC.basis_of_rep
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T09:41:28.149826+00:00
-- url     : https://prove2.me/theorems/beee3f56-ecdc-5d56-b9b8-f17195272a4c
-- title:
--   Sec BC: basis of rep
-- statement:
--   The Sec BC construction uses the basis of rep property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/SecBaseChangeOfPerf.lean#L250-L287
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/AbelianSchemeLawProofs/SecBaseChangeOfPerf.lean#L250-L287

import Mathlib
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_3c.hex_ea.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_SecBaseChangeAnySt
import Definitions.hex_c7.hex_08.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_ValCalc
import Definitions.hex_c2.hex_73.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_BCTools
import Definitions.hex_c5.hex_88.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_BirationalGeometry_ToroidalCompactification_AmplePt
import Definitions.hex_60.hex_b5.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_SecBaseChangeOfPerf
import Theorems.hex_4d.hex_99.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_isGen_iff
import Theorems.hex_01.hex_d8.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_iso_linComb
import Theorems.hex_b8.hex_45.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_mem_pull
import Theorems.hex_a7.hex_ec.Thm_ReciprocityTheory_ChartRestriction_G_Semi_LB_isGen_iff

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory.AbLaw
open ReciprocityTheory.ChartRestriction.G.Geo.Tor (gs gm gs_eq gs_res gs_pull gs_mul gs_unit fn_ext sec_trans ChartPull chartPullSame
  gm_pull_g gm_linComb mem_pull LBIso iso_linComb isGen_iff)
noncomputable section
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.AbLaw.SecBC
variable {S : Scheme.{0}} (A : Over S) [GrpObj A] (L : LB A.left) (n : ℤ) {R : Type} [CommRing R]
  {t₀ : Spec (CommRingCat.of R) ⟶ S} {T T' : Over S}
variable {A L n} (F : Perf (fst (Over.mk t₀) A).left (LPow A L n (Over.mk t₀)))
variable {F}

theorem GlobalTheory.AbLaw.SecBC.basis_of_rep [IsAffine T.left] (h : T ⟶ Over.mk t₀) {m : ℕ} (B : Matrix (Fin F.a) (Fin m) R)
    (hB : F.D₀ * B = 0)
    (hu : ∀ v : Fin F.a → Γ(T.left, ⊤), (F.D₀.map (cfun h)).mulVec v = 0 →
      ∃! z : Fin m → Γ(T.left, ⊤), (B.map (cfun h)).mulVec z = v)
    (b : Fin m → LB.Sec (LPow A L n T)) (hb : ∀ i, RepAt F h (fun k => cfun h (B k i)) (b i)) :
    LinearIndependent Γ(T.left, ⊤) (fun i => (SecM.ofSec A (b i) : SecM A L n T)) ∧
      Submodule.span Γ(T.left, ⊤) (Set.range fun i => (SecM.ofSec A (b i) : SecM A L n T)) = ⊤ := by sorry
