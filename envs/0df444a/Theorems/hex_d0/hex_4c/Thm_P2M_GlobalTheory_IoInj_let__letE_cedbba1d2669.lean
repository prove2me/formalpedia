-- Prove2me | Theorems.hex_d0.hex_4c.Thm_P2M_GlobalTheory_IoInj_let__letE_cedbba1d2669
-- name    : P2M_GlobalTheory_IoInj_let__letE_cedbba1d2669
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T09:42:21.587219+00:00
-- url     : https://prove2.me/theorems/d04cbb1b-0ccd-54ef-b4cc-2dd2221ee19b
-- title:
--   P2 M Global Theory Io Inj let  let E cedbba1d2669: P2 M Global Theory Io Inj let  let E cedbba1d2669
-- statement:
--   The P2 M Global Theory Io Inj let  let E cedbba1d2669 construction uses the P2 M Global Theory Io Inj let  let E cedbba1d2669 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionInjectiveSaturatedInter.lean#L314-L321
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/WachInclusionInjectiveSaturatedInter.lean#L314-L321

import Mathlib
import Definitions.hex_ab.hex_b9.Def_Formalism_LocalRingCardinality_AdicCompletionLocal_LocTied
import Definitions.hex_b1.hex_ac.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_ExistsOfLayers
import Definitions.hex_37.hex_a4.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_IntegersCompleteDVR
import Definitions.hex_ce.hex_7a.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_TiltWittEqZeroOfPrimeMulEqZero
import Definitions.hex_ff.hex_16.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_WachInclusionInjectiveSaturatedInter
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.IoInj
open PowerSeries
open Formalism.BasicNotions Formalism.BasicNotions.Loc Formalism.WeaklyAdmissibleFiltrations TensorProduct GlobalTheory.HWL

theorem P2M_GlobalTheory_IoInj_let__letE_cedbba1d2669 {O : Type} [CommRing O] {n : ℕ} (φ₀ : O⟦X⟧ →ₐ[O] O⟦X⟧) (i : ZMod n) :
    letφ φ₀ (Pi.single i 1 : LetA O n) = Pi.single (i + 1) 1 := by sorry

alias «GlobalTheory».«IoInj».«letφ_letE» := P2M_GlobalTheory_IoInj_let__letE_cedbba1d2669
