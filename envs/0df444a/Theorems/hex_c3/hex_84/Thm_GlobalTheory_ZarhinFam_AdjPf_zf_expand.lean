-- Prove2me | Theorems.hex_c3.hex_84.Thm_GlobalTheory_ZarhinFam_AdjPf_zf_expand
-- name    : GlobalTheory.ZarhinFam.AdjPf.zf_expand
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T20:13:09.59279+00:00
-- url     : https://prove2.me/theorems/c3841087-062f-505a-9685-d002e879f16d
-- title:
--   Adj Pf: zf expand
-- statement:
--   The Adj Pf construction uses the zf expand property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinOrderActionRosatiAdjoint.lean#L36-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ZarhinOrderActionRosatiAdjoint.lean#L36-L49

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

theorem GlobalTheory.ZarhinFam.AdjPf.zf_expand {q : U → V → C} {l : U → V} {m : V → U} {d : ℕ}
    (h₁ : ∀ a a' b, q (a * a') b = q a b + q a' b) (h₂ : ∀ a b b', q a (b * b') = q a b + q a b')
    (hp : ∀ a a', q a (l a') = q a' (l a)) (hm : ∀ b b', q (m b) b' = q (m b') b)
    (hd : ∀ a b, q (m b) (l a) = (d : ℤ) • q a b) (x a b c e : Matrix (Fin 4) (Fin 4) ℤ)
    (u : Fin 4 → U) (v : Fin 4 → V) (u' : Fin 4 → U) (v' : Fin 4 → V) :
    zf q l m x (fun i => ∏ j, (u j ^ a j i * m (v j) ^ b j i)) (fun i => ∏ j, (l (u j) ^ c j i * v j ^ e j i)) u' v' =
      ∑ j, ∑ k, ((a + c * x) j k • q (u j) (l (u' k)) + (a * x.transpose + (d : ℤ) • c) j k • q (u j) (v' k) +
        ((d : ℤ) • b + e * x) j k • q (u' k) (v j) + (b * x.transpose + e) j k • q (m (v j)) (v' k)) := by sorry
