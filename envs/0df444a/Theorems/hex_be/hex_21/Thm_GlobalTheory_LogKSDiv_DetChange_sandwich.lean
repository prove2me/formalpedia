-- Prove2me | Theorems.hex_be.hex_21.Thm_GlobalTheory_LogKSDiv_DetChange_sandwich
-- name    : GlobalTheory.LogKSDiv.DetChange.sandwich
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-10T16:45:59.240939+00:00
-- url     : https://prove2.me/theorems/be21cbd5-6bbc-5142-96c8-792f57796d32
-- title:
--   Det Change: sandwich
-- statement:
--   The Det Change construction uses the sandwich property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetFrameChangeBalancedTensorsCmType.lean#L21-L24
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetFrameChangeBalancedTensorsCmType.lean#L21-L24

import Definitions.hex_b5.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FlatFrameApply
import Definitions.hex_2d.hex_3b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetBlockChangeOfBasisViaTwoFamiliesImplicit
import Definitions.hex_1a.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetFrameChangeBalancedTensorsCmType
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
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
open GlobalTheory GlobalTheory.LogKSDiv GlobalTheory.LogKSDiv.DetChange
open GlobalTheory.LogKSDiv
open Classical

theorem GlobalTheory.LogKSDiv.DetChange.sandwich {ι κ K : Type} [Fintype ι] [DecidableEq ι] [CommRing K] (B : Matrix ι κ K) (a b : ι) (x y : κ) :
    (Matrix.transpose B * Matrix.of (fun u v => (if u = a ∧ v = b then (1 : K) else 0) + (if u = b ∧ v = a then 1 else 0)) * B) x y =
      B a x * B b y + B b x * B a y := by sorry
