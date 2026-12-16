-- Prove2me | Theorems.hex_7b.hex_20.Thm_P2M_GlobalTheory_KSFrameChange_sum_four_comm__cce2d40c710d
-- name    : P2M_GlobalTheory_KSFrameChange_sum_four_comm__cce2d40c710d
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-15T22:35:33.877985+00:00
-- url     : https://prove2.me/theorems/7b201538-a360-5773-b436-f41f0cce3d07
-- title:
--   P2 M Global Theory KSFrame Change sum four comm  cce2d40c710d: P2 M Global Theory KSFrame Change sum four comm  cce2d40c710d
-- statement:
--   The P2 M Global Theory KSFrame Change sum four comm  cce2d40c710d construction uses the P2 M Global Theory KSFrame Change sum four comm  cce2d40c710d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KodairaSpencerChangeOfTangentFrame.lean#L38-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/KodairaSpencerChangeOfTangentFrame.lean#L38-L41

import Definitions.hex_b5.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFrameApply
import Definitions.hex_8c.hex_72.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SndSectionValueTranslateProdFirstOrderLinearStatement
import Definitions.hex_54.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TranslateTangentCombinationEqProdStatement
import Definitions.hex_c6.hex_58.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KodairaSpencerChangeOfTangentFrame
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory AlgebraicGeometry TopologicalSpace Limits NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor Formalism.L2.Pj Formalism.BasicNotions
open ReciprocityTheory.ChartRestriction.G.Out (nonzeroLocus)
open GlobalTheory GlobalTheory.CechPic GlobalTheory.Vanishing GlobalTheory.CompHS GlobalTheory.CovTop GlobalTheory.HSApp GlobalTheory.Cartier
open GlobalTheory.AllWt (Psi wtOf cuspOn cuspW secZ ptF LiesOn)
open GlobalTheory.FlagMod (FlagCover)
open GlobalTheory.CompHt (hodgeWt)
open GlobalTheory.LevDesc (TypeFrame grpHR grpGHR levDet secRing move)
open GlobalTheory.IndefiniteRowSideFullHecke.LevelStructureAutomorphisms (LevelAut)
open GlobalTheory.OrbitSep
set_option autoImplicit false
noncomputable section
attribute [local instance] Over.cartesianMonoidalCategory
open MonoidalCategory CartesianMonoidalCategory MonObj
open GlobalTheory GlobalTheory.KSFrameChange

theorem P2M_GlobalTheory_KSFrameChange_sum_four_comm__cce2d40c710d {R : Type} [AddCommMonoid R] {ι₁ ι₂ ι₃ ι₄ : Type} [Fintype ι₁] [Fintype ι₂] [Fintype ι₃]
    [Fintype ι₄] (F : ι₁ → ι₂ → ι₃ → ι₄ → R) :
    ∑ a, ∑ b, ∑ x, ∑ y, F a b x y = ∑ x, ∑ y, ∑ b, ∑ a, F a b x y := by sorry

alias «GlobalTheory».«KSFrameChange».«sum_four_comm'» := P2M_GlobalTheory_KSFrameChange_sum_four_comm__cce2d40c710d
