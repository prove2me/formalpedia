-- Prove2me | Theorems.hex_c1.hex_d2.Thm_GlobalTheory_ProvisionalDivX_nonempty_mjForm
-- name    : GlobalTheory.ProvisionalDivX.nonempty_mjForm
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T01:24:59.051115+00:00
-- url     : https://prove2.me/theorems/c1d222ec-eb14-5ca8-951e-505f1f680e61
-- title:
--   Provisional Div X: nonempty mj Form
-- statement:
--   The Provisional Div X construction uses the nonempty mj Form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsProvisionalDivX.lean#L160-L179
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsProvisionalDivX.lean#L160-L179

import Mathlib
import Definitions.hex_24.hex_b6.Def_Formalism_LocalRingCardinality_DataExtra
import Definitions.hex_bc.hex_87.Def_Formalism_LocalRingCardinality_DataRRMetric
import Definitions.hex_3b.hex_0c.Def_Formalism_LocalToGlobal_LatticeGeometry_DegFlLApply
import Definitions.hex_96.hex_a8.Def_Formalism_LocalToGlobal_LatticeGeometry_CmTypeMeetsConjugatePair
import Definitions.hex_ab.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_PointGlobalSectionsNeBot
import Definitions.hex_96.hex_17.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsProvisionalShimX
import Definitions.hex_bb.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_NonemptyRingHomComplexOfLeContinuum
import Definitions.hex_60.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_SubRkOfPsiOfEqRkOfCEmb
import Definitions.hex_dd.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsFramesNormAtEqNorm
import Definitions.hex_3f.hex_98.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsProvisionalDivX
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions NumberField
noncomputable section
open GlobalTheory GlobalTheory.ProvisionalDivX

theorem GlobalTheory.ProvisionalDivX.nonempty_mjForm (D : D7) (j : ℕ)
    (h : 1 ≤ j → j ≤ D.R.m → ∃ (n : ℕ) (c : Module.Basis (Fin n) ℂ (D.what₂.Mj j)),
      ∀ v ∈ (D.what₂.MjLat j).gen, ∀ i, c.repr v i ∈ Set.range D.what₂.embLL) :
    Nonempty (MjForm D j) := by sorry
