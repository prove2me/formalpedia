-- Prove2me | Theorems.hex_79.hex_20.Thm_GlobalTheory_ZarhinFam_AdjPf_zf_adj
-- name    : GlobalTheory.ZarhinFam.AdjPf.zf_adj
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T18:05:25.637486+00:00
-- url     : https://prove2.me/theorems/792056f9-21ee-50a8-9eb1-2792484622e5
-- title:
--   Adj Pf: zf adj
-- statement:
--   The Adj Pf construction uses the zf adj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinOrderActionRosatiAdjoint.lean#L51-L66
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinOrderActionRosatiAdjoint.lean#L51-L66

import Mathlib
import Definitions.hex_46.hex_7b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KappaOK
import Definitions.hex_15.hex_f2.Def_Development_AbelianVarietyTheory_Proofs_ModuliProofs_AbelianSchemeIdPowFiniteEtaleSurjective
import Definitions.hex_43.hex_6d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ZarhinOrderActionRosatiAdjoint
import Theorems.hex_1c.hex_18.Thm_Formalism_MainNotions_Lnk_Mod_hm
import Theorems.hex_eb.hex_87.Thm_GlobalTheory_UnipotentInvariant_BiInvariant_transpose
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d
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

theorem GlobalTheory.ZarhinFam.AdjPf.zf_adj {q : U → V → C} {l : U → V} {m : V → U} {d : ℕ}
    (h₁ : ∀ a a' b, q (a * a') b = q a b + q a' b) (h₂ : ∀ a b b', q a (b * b') = q a b + q a b')
    (hp : ∀ a a', q a (l a') = q a' (l a)) (hm : ∀ b b', q (m b) b' = q (m b') b)
    (hd : ∀ a b, q (m b) (l a) = (d : ℤ) • q a b) (x a b c e a' b' c' e' : Matrix (Fin 4) (Fin 4) ℤ)
    (e₁ : a' + c' * x = (a + c * x).transpose) (e₂ : a' * x.transpose + (d : ℤ) • c' = ((d : ℤ) • b + e * x).transpose)
    (e₃ : (d : ℤ) • b' + e' * x = (a * x.transpose + (d : ℤ) • c).transpose)
    (e₄ : b' * x.transpose + e' = (b * x.transpose + e).transpose)
    (u : Fin 4 → U) (v : Fin 4 → V) (u' : Fin 4 → U) (v' : Fin 4 → V) :
    zf q l m x (fun i => ∏ j, (u j ^ a j i * m (v j) ^ b j i)) (fun i => ∏ j, (l (u j) ^ c j i * v j ^ e j i)) u' v' =
      zf q l m x u v (fun i => ∏ j, (u' j ^ a' j i * m (v' j) ^ b' j i))
        (fun i => ∏ j, (l (u' j) ^ c' j i * v' j ^ e' j i)) := by sorry
