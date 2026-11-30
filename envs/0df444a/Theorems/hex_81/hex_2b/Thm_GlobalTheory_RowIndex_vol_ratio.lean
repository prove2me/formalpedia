-- Prove2me | Theorems.hex_81.hex_2b.Thm_GlobalTheory_RowIndex_vol_ratio
-- name    : GlobalTheory.RowIndex.vol_ratio
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T01:41:10.50648+00:00
-- url     : https://prove2.me/theorems/812bc9ce-17f5-563c-afe1-b008d9c139a8
-- title:
--   Row Index: vol ratio
-- statement:
--   The Row Index construction uses the vol ratio property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolRatioProd.lean#L35-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/VolRatioProd.lean#L35-L44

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

theorem GlobalTheory.RowIndex.vol_ratio {I : AutInst} {g : ℕ} {Q : Type} [Group Q] (ρ : Red I g Q) (μf : Measure I.Gf)
    [μf.IsHaarMeasure] (hg : 1 ≤ g) (S : Set Q) :
    (μf I.Kset).toReal / (μf {x | x ∈ I.Kset ∧ ρ.toFun x ∈ S}).toReal = (Nat.card Q : ℝ) / (Nat.card S : ℝ) := by sorry
