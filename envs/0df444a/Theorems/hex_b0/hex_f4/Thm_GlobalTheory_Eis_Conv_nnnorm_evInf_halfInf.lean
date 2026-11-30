-- Prove2me | Theorems.hex_b0.hex_f4.Thm_GlobalTheory_Eis_Conv_nnnorm_evInf_halfInf
-- name    : GlobalTheory.Eis.Conv.nnnorm_evInf_halfInf
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T19:15:20.001354+00:00
-- url     : https://prove2.me/theorems/b0f4437c-9743-5de5-983a-a65741b8a575
-- title:
--   Conv: nnnorm ev Inf half Inf
-- statement:
--   The Conv construction uses the nnnorm ev Inf half Inf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TensorIdeleNormalizedAbsIdeleHalfAtInfinity.lean#L29-L38
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/TensorIdeleNormalizedAbsIdeleHalfAtInfinity.lean#L29-L38

import Mathlib
import Definitions.hex_56.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ValHalfInf
import Definitions.hex_92.hex_52.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_ExistsCompactAdeleRingModNumberField
import Definitions.hex_2e.hex_46.Def_Development_AbelianVarietyTheory_Proofs_HeightProofs_CocompactTensor
import Definitions.hex_66.hex_3c.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_TensorIdeleNormalizedAbsIdeleHalfAtInfinity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis GlobalTheory.Eis.Conv
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.UG GlobalTheory.Doubling GlobalTheory.AdelicU

theorem GlobalTheory.Eis.Conv.nnnorm_evInf_halfInf (F : Type) [Field F] [NumberField F] (w : InfinitePlace F) :
    ‖evInf F w (halfInf F).1‖₊ = 2⁻¹ := by sorry
