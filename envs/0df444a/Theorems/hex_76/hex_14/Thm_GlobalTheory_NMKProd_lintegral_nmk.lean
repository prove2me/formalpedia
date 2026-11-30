-- Prove2me | Theorems.hex_76.hex_14.Thm_GlobalTheory_NMKProd_lintegral_nmk
-- name    : GlobalTheory.NMKProd.lintegral_nmk
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T00:57:24.065281+00:00
-- url     : https://prove2.me/theorems/76145974-2295-5170-b833-cb8f2dd0ace0
-- title:
--   NMKProd: lintegral nmk
-- statement:
--   The NMKProd construction uses the lintegral nmk property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaNMKIntegrationPiProduct.lean#L8-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/IwasawaNMKIntegrationPiProduct.lean#L8-L27

import Mathlib
import Definitions.hex_a9.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_LintegralFintypeProd
import Definitions.hex_ba.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_IwasawaNMKIntegrationPiProduct
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory
open GlobalTheory GlobalTheory.NMKProd

theorem GlobalTheory.NMKProd.lintegral_nmk {H : Type} [Mul H] [MeasurableSpace H] [MeasurableMul₂ H]
    (a b k : Measure H) [SFinite a] [SFinite b] [SFinite k] (d : H → ENNReal) (hd : Measurable d)
    (φ : H → ENNReal) (hφ : Measurable φ) :
    ∫⁻ g, φ g ∂(((a.prod (b.prod k)).withDensity fun x => d x.2.1).map
        fun x : H × H × H => x.1 * x.2.1 * x.2.2) =
      ∫⁻ u, ∫⁻ m, d m * ∫⁻ z, φ (u * m * z) ∂k ∂b ∂a := by sorry
