-- Prove2me | Theorems.hex_cf.hex_46.Thm_P2M_GlobalTheory_GenInterior_exists_j__eq_genericPoint_86a5707e91f5
-- name    : P2M_GlobalTheory_GenInterior_exists_j__eq_genericPoint_86a5707e91f5
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-10T14:27:14.441109+00:00
-- url     : https://prove2.me/theorems/cf465849-017e-51f6-85a1-5074843deba9
-- title:
--   P2 M Global Theory Gen Interior exists j  eq generic Point 86a5707e91f5: P2 M Global Theory Gen Interior exists j  eq generic Point 86a5707e91f5
-- statement:
--   The P2 M Global Theory Gen Interior exists j  eq generic Point 86a5707e91f5 construction uses the P2 M Global Theory Gen Interior exists j  eq generic Point 86a5707e91f5 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsRestMore.lean#L18-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ImportsRestMore.lean#L18-L26

import Mathlib
import Definitions.hex_f5.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExOfHodgeWt
import Definitions.hex_f6.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImportsRestMore
import Theorems.hex_11.hex_a9.Thm_GlobalTheory_Ex_OneGen_ThG_move
import Theorems.hex_c5.hex_4e.Thm_GlobalTheory_ZH_TwSec_Fam_move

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
open GlobalTheory GlobalTheory.GenInterior

theorem P2M_GlobalTheory_GenInterior_exists_j__eq_genericPoint_86a5707e91f5 (E : Type) [Field E] [NumberField E] [IsCMField E]
    (H : ReciprocityTheory.ChartRestriction.G.Geo.Tor.Host E) (Dw : Datum H) (l : Level H) (Xo : Moduli Dw l) (c : Coeff l)
    (TF : TorFlag Xo c) (Z : Comp Xo c) [IsIntegral (X₀ TF.Y Z)] :
    ∃ v : V₀ TF.Y Z, j₀ TF.Y Z v = genericPoint (X₀ TF.Y Z) := by sorry

alias «GlobalTheory».«GenInterior».«exists_j₀_eq_genericPoint» := P2M_GlobalTheory_GenInterior_exists_j__eq_genericPoint_86a5707e91f5
