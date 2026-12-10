-- Prove2me | Theorems.hex_d3.hex_87.Thm_P2M_GlobalTheory_LocM_At_htToMdl___4a05c195daca
-- name    : P2M_GlobalTheory_LocM_At_htToMdl___4a05c195daca
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-10T10:49:51.827048+00:00
-- url     : https://prove2.me/theorems/d3870516-89c4-5109-b640-ffebf4d54630
-- title:
--   P2 M Global Theory Loc M At ht To Mdl   4a05c195daca: P2 M Global Theory Loc M At ht To Mdl   4a05c195daca
-- statement:
--   The P2 M Global Theory Loc M At ht To Mdl   4a05c195daca construction uses the P2 M Global Theory Loc M At ht To Mdl   4a05c195daca property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PairVEqZeroOfMemLieSpan.lean#L81-L82
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/AutomorphicMembership/PairVEqZeroOfMemLieSpan.lean#L81-L82

import Mathlib
import Definitions.hex_89.hex_ad.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsGrpPullbackAbVarModel
import Definitions.hex_5f.hex_cd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_PairVEqZeroOfMemLieSpan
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
open CategoryTheory Limits AlgebraicGeometry NumberField
open scoped TensorProduct NNReal
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Out ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Pdiv ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory.EigenSplit GlobalTheory.HTLat GlobalTheory.ShFam Formalism.L2.Pj Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ModuliIntegralCharts
open Formalism.MainNotions.DIV.Cons (SCF intO)
open GlobalTheory GlobalTheory.LocM
variable {D : D7} {A : Amb D} {N j : ℕ} {S : Sig A N j} {κ : Lv A} {p : ℕ}
open GlobalTheory.LocM.At
variable (ct : At S κ p)

theorem P2M_GlobalTheory_LocM_At_htToMdl___4a05c195daca {Z : ct.Mdl} (y : ct.Pt Z) : letI : Fact p.Prime := ⟨ct.hp⟩
    ct.htToMdl y ≫ Z.tMap.φ = htToModel (ct.dat y) := by sorry

alias «GlobalTheory».«LocM».«At».«htToMdl_φ» := P2M_GlobalTheory_LocM_At_htToMdl___4a05c195daca
