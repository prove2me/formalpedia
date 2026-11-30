-- Prove2me | Theorems.hex_c6.hex_b2.Thm_GlobalTheory_LieExtProj_act_finset
-- name    : GlobalTheory.LieExtProj.act_finset
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T22:39:19.024687+00:00
-- url     : https://prove2.me/theorems/c6b2e0f9-ce55-5cfb-bcf8-bb71fcf36376
-- title:
--   Lie Ext Proj: act finset
-- statement:
--   The Lie Ext Proj construction uses the act finset property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenPartSplitsByIdempotentMatricesDomain.lean#L48-L54
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EigenPartSplitsByIdempotentMatricesDomain.lean#L48-L54

import Mathlib
import Definitions.hex_3c.hex_04.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_Divisors__HenselianLocalRingOfIsAdicComplete_9ef685ba288a59a1
import Definitions.hex_27.hex_bd.Def_Development_AbelianVarietyTheory_Definitions_AbelianSchemeLaws_FirstCohomologyVanishesSpecOfIsLocalRing
import Definitions.hex_b5.hex_70.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_ExistsGenPullTriv
import Definitions.hex_f5.hex_52.Def_Development_AbelianVarietyTheory_Definitions_Uniformization_IsCPPullback
import Definitions.hex_44.hex_76.Def_Development_AbelianVarietyTheory_Statements_SemistableTorsion_SemistableFin
import Definitions.hex_af.hex_64.Def_Development_AbelianVarietyTheory_Definitions_Degenerations_OfDerivationFnOn
import Definitions.hex_02.hex_79.Def_Development_AbelianVarietyTheory_Definitions_Divisors_NotCompactOfMEqOne
import Definitions.hex_ce.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenPartSplitsByIdempotentMatricesDomain
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory CategoryTheory.Limits MonoidalCategory CartesianMonoidalCategory MonObj AlgebraicGeometry NumberField
open ReciprocityTheory.ChartRestriction.G ReciprocityTheory.ChartRestriction.G.Semi ReciprocityTheory.ChartRestriction.G.Geo.Tor
open GlobalTheory GlobalTheory.AbLaw GlobalTheory.UU GlobalTheory.LN GlobalTheory.Raynaud IsLocalRing
open scoped CategoryTheory.Obj
open GlobalTheory.UPel.HT
open GlobalTheory GlobalTheory.LieExtProj
open Matrix
variable {W : Type} [CommRing W] {n : ℕ} {R' : Type} [CommRing R'] (β : W →+* R') (v : Fin n → R')

theorem GlobalTheory.LieExtProj.act_finset {κ : Type} (F : κ → Matrix (Fin n) (Fin n) W) (S : κ → R')
    (h : ∀ j, ((F j).map β) *ᵥ v = S j • v) (s : Finset κ) :
    ((∑ j ∈ s, F j).map β) *ᵥ v = (∑ j ∈ s, S j) • v := by sorry
