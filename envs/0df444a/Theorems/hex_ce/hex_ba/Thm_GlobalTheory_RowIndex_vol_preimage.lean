-- Prove2me | Theorems.hex_ce.hex_ba.Thm_GlobalTheory_RowIndex_vol_preimage
-- name    : GlobalTheory.RowIndex.vol_preimage
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:41:04.094914+00:00
-- url     : https://prove2.me/theorems/ceba46aa-4fef-5826-9929-b60ebf655618
-- title:
--   Row Index: vol preimage
-- statement:
--   The Row Index construction uses the vol preimage property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolRatioProd.lean#L12-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolRatioProd.lean#L12-L33

import Mathlib
import Definitions.hex_6c.hex_a0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_GlobAut
import Definitions.hex_8f.hex_6e.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_GapAtLeast
import Definitions.hex_66.hex_eb.Def_Development_AbelianVarietyTheory_Definitions_SemilocalFrames_ExistsReduction
import Definitions.hex_16.hex_55.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_InflationBasic
import Definitions.hex_35.hex_fa.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_VolRatioProd
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MeasureTheory Formalism.MainNotions.S GlobalTheory.RowLev NumberField IsDedekindDomain Matrix
open scoped Classical
open GlobalTheory GlobalTheory.RowIndex

theorem GlobalTheory.RowIndex.vol_preimage {I : AutInst} {g : ℕ} {Q : Type} [Group Q] (ρ : Red I g Q) (μf : Measure I.Gf)
    [μf.IsHaarMeasure] (hg : 1 ≤ g) (S : Set Q) :
    (μf {x | x ∈ I.Kset ∧ ρ.toFun x ∈ S}).toReal = (Nat.card S : ℝ) * (μf (I.Kg g)).toReal := by sorry
