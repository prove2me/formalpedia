-- Prove2me | Theorems.hex_c7.hex_24.Thm_GlobalTheory_Core_Rk_RapidInt_norm_toMixed_le
-- name    : GlobalTheory.Core.Rk.RapidInt.norm_toMixed_le
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T18:10:51.535677+00:00
-- url     : https://prove2.me/theorems/c7241252-b8b8-5585-9e0f-6e6db63590d7
-- title:
--   Rapid Int: norm to Mixed le
-- statement:
--   The Rapid Int construction uses the norm to Mixed le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntegrableOfRapidDecay.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/IntegrableOfRapidDecay.lean#L35-L43

import Mathlib
import Definitions.hex_c0.hex_cf.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsResRing
import Definitions.hex_bb.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IntegrableOfRapidDecay
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Core GlobalTheory.Core.Rk GlobalTheory.Core.Rk.RapidInt
open scoped TensorProduct ENNReal NNReal ComplexConjugate Matrix Topology
open NumberField IsDedekindDomain MeasureTheory Filter Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.Cont GlobalTheory.GaugeEx GlobalTheory.Core.Rk.NSing
open NumberField.mixedEmbedding
open scoped Classical
variable (F : Type) [Field F] [NumberField F]

theorem GlobalTheory.Core.Rk.RapidInt.norm_toMixed_le (y : InfiniteAdeleRing F) :
    ‖InfiniteAdeleRing.ringEquiv_mixedSpace F y‖ ≤ ∑ v, ‖y v‖ := by sorry
