-- Prove2me | Theorems.hex_d3.hex_a3.Thm_GlobalTheory_MinorWeight_sum_le_sum_of_injective
-- name    : GlobalTheory.MinorWeight.sum_le_sum_of_injective
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T06:19:45.138482+00:00
-- url     : https://prove2.me/theorems/d3a3c9c5-c2bd-5c13-805b-ac01a28d0850
-- title:
--   Minor Weight: sum le sum of injective
-- statement:
--   The Minor Weight construction uses the sum le sum of injective property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MinorProductTorusWeightBlockTranslates.lean#L16-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/MinorProductTorusWeightBlockTranslates.lean#L16-L35

import Mathlib
import Definitions.hex_5e.hex_ae.Def_Formalism_LocalToGlobal_IndefiniteReal_ExistsChosenExtremalVector
import Definitions.hex_4a.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_MinorProductTorusWeightBlockTranslates
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.MainNotions.S Formalism.L2.Theta Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Mult Formalism.IndefR.Datum Formalism.IndefR.FWT NumberField Matrix
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.MinorWeight

theorem GlobalTheory.MinorWeight.sum_le_sum_of_injective {k : ℕ} (f : Fin k → ℕ) (hf : Function.Injective f) :
    ∑ β : Fin k, (β : ℕ) ≤ ∑ β, f β := by sorry
