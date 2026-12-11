-- Prove2me | Theorems.hex_ce.hex_94.Thm_GlobalTheory_T_interiorLevelAction_eq_restriction_levelMove_inv
-- name    : GlobalTheory.T.interiorLevelAction_eq_restriction_levelMove_inv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-10T21:48:29.940478+00:00
-- url     : https://prove2.me/theorems/ce940ceb-45d1-5c2b-b829-160352fc93e6
-- title:
--   T: interior Level Action eq restriction level Move inv
-- statement:
--   The T construction uses the interior Level Action eq restriction level Move inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InteriorLevelActionEqRestrictionLevelMoveInvStatement.lean#L17-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/InteriorLevelActionEqRestrictionLevelMoveInvStatement.lean#L17-L18

import Mathlib
import Definitions.hex_59.hex_2c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InteriorLevelActionEqRestrictionLevelMoveInv
import Mathlib
import Definitions.hex_16.hex_18.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_GrpObjPullG
import Definitions.hex_70.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ComponentStabilizerActsByLevelChange
import Definitions.hex_79.hex_db.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InteriorLevelActionEqRestrictionLevelMoveInvStatement
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_24.hex_06.Thm_GlobalTheory_FrameBiextId_hA
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move
import Theorems.hex_63.hex_6c.Thm_ReciprocityTheory_ChartRestriction_G_Out_TLinPf_hA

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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.interiorLevelAction_eq_restriction_levelMove_inv : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l) (TF : TorFlag Xo c) (Z : Comp Xo c) (hpq : 1 ≤ Dw.p + Dw.q) (hA : l.A.Coprime l.M) (Γ : Type) [Group Γ] (ι : Γ →* LevelAut Dw l) (ρ : Γ →* Aut (V₀ TF.Y Z)), ActsBy ι ρ → ∀ γ : Γ, (ρ γ).hom ≫ i₀ TF.Y Z = i₀ TF.Y Z ≫ GlobalTheory.CompLevelStab.mvF hpq hA Xo c (ι γ)⁻¹ := by sorry
