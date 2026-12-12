-- Prove2me | Theorems.hex_4d.hex_91.Thm_GlobalTheory_PolFan_toReal_mem_psdCone_of_nonneg
-- name    : GlobalTheory.PolFan.toReal_mem_psdCone_of_nonneg
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T05:12:44.317377+00:00
-- url     : https://prove2.me/theorems/4d91400b-aecb-5498-97b8-97391d46ea15
-- title:
--   Pol Fan: to Real mem psd Cone of nonneg
-- statement:
--   The Pol Fan construction uses the to Real mem psd Cone of nonneg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntBilinFormToRealMemBalancedPsdCone.lean#L8-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IntBilinFormToRealMemBalancedPsdCone.lean#L8-L14

import Mathlib
import Definitions.hex_b5.hex_93.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NotIsPrimZero
import Definitions.hex_e4.hex_54.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_NonnegSumSmulIntBilinFormToRealMemPsdCone
import Definitions.hex_87.hex_a2.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IntBilinFormToRealMemBalancedPsdCone
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField ReciprocityTheory.ChartRestriction.G.Geo.Tor GlobalTheory.Toroidal GlobalTheory.LocM GlobalTheory.TorRef GlobalTheory.PolFan
open GlobalTheory GlobalTheory.PolFan

theorem GlobalTheory.PolFan.toReal_mem_psdCone_of_nonneg : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (H : Host E) (X : Type)
    [AddCommGroup X] [Module (𝓞 E) X] [Module.Finite (𝓞 E) X] [Module.Projective (𝓞 E) X]
    (β : LinearMap.BilinForm ℤ X), β ∈ balForms H.bar X → (∀ y, 0 ≤ β y y) → toReal β ∈ psdCone H.bar X := by sorry
