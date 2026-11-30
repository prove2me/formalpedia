-- Prove2me | Theorems.hex_aa.hex_82.Thm_GlobalTheory_ThetaPtDet_exists_thetaPt_of_level
-- name    : GlobalTheory.ThetaPtDet.exists_thetaPt_of_level
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T08:08:54.313635+00:00
-- url     : https://prove2.me/theorems/aa825d8f-6760-52c2-a1cf-2b3f88962aa1
-- title:
--   Theta Pt Det: exists theta Pt of level
-- statement:
--   The Theta Pt Det construction uses the exists theta Pt of level property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/TorsionEndomorphisms/EndDeterminedOnTorsion.lean#L177-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Statements/TorsionEndomorphisms/EndDeterminedOnTorsion.lean#L177-L181

import Mathlib
import Definitions.hex_78.hex_a1.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_GlobalSectionsRankAlgClosed
import Definitions.hex_f6.hex_57.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_RosatiAdj
import Definitions.hex_e4.hex_05.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_ExtensionDescent_Theta1
import Definitions.hex_06.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_AbelianSchemeLawProofs_PolBaseChangeOfRelAmpleLocal
import Definitions.hex_7f.hex_70.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_ExistsGeneratorOfIsField
import Definitions.hex_71.hex_89.Def_Development_AbelianVarietyTheory_Statements_TorsionEndomorphisms_EndDeterminedOnTorsion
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
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi
attribute [local instance] Over.cartesianMonoidalCategory
open GlobalTheory
open GlobalTheory.ThetaPtDet
open scoped CategoryTheory.Obj

theorem GlobalTheory.ThetaPtDet.exists_thetaPt_of_level (hLaw : Laws) (K : Type) [Field K] [IsAlgClosed K]
    (P : PolAV (Spec (CommRingCat.of K))) {g : ℕ} (hg : P.g = g) (N' : ℕ) (ho : Odd N') (hK : (N' : K) ≠ 0)
    {ze : Γ(Spec (CommRingCat.of K), ⊤)ˣ} (lev : Level P (N' ^ 2) ze) :
    ∃ v, IsThetaPt P N' (levelPoint lev hg) v := by sorry
