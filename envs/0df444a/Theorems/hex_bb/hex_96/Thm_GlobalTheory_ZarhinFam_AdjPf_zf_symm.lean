-- Prove2me | Theorems.hex_bb.hex_96.Thm_GlobalTheory_ZarhinFam_AdjPf_zf_symm
-- name    : GlobalTheory.ZarhinFam.AdjPf.zf_symm
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:07:02.936883+00:00
-- url     : https://prove2.me/theorems/bb964819-7e61-5f55-a53d-9960a889b8f4
-- title:
--   Adj Pf: zf symm
-- statement:
--   The Adj Pf construction uses the zf symm property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinOrderActionRosatiAdjoint.lean#L29-L34
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinOrderActionRosatiAdjoint.lean#L29-L34

import Mathlib
import Definitions.hex_46.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaOK
import Definitions.hex_15.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianSchemeIdPowFiniteEtaleSurjective
import Definitions.hex_43.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinOrderActionRosatiAdjoint
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_38.hex_f6.Thm_ReciprocityTheory_L2DbarEstimates_Y_b

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open AlgebraicGeometry CategoryTheory Limits MonoidalCategory CartesianMonoidalCategory MonObj NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.UPel.HT GlobalTheory.SiegelTor GlobalTheory.EndLoc
open GlobalTheory.CechPic GlobalTheory.AbDual
open GlobalTheory GlobalTheory.ZarhinFam GlobalTheory.ZarhinFam.AdjPf
variable {U V C : Type*} [CommGroup U] [CommGroup V] [AddCommGroup C]

theorem GlobalTheory.ZarhinFam.AdjPf.zf_symm {q : U → V → C} {l : U → V} {m : V → U} (hp : ∀ a a', q a (l a') = q a' (l a))
    (hm : ∀ b b', q (m b) b' = q (m b') b) (x : Matrix (Fin 4) (Fin 4) ℤ) (u : Fin 4 → U) (v : Fin 4 → V)
    (u' : Fin 4 → U) (v' : Fin 4 → V) : zf q l m x u v u' v' = zf q l m x u' v' u v := by sorry
