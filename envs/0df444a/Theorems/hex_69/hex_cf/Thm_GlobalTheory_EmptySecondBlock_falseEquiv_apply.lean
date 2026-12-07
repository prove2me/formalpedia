-- Prove2me | Theorems.hex_69.hex_cf.Thm_GlobalTheory_EmptySecondBlock_falseEquiv_apply
-- name    : GlobalTheory.EmptySecondBlock.falseEquiv_apply
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:25:56.883303+00:00
-- url     : https://prove2.me/theorems/69cf251c-c03a-5e90-97da-c459fe7cd176
-- title:
--   Empty Second Block: false Equiv apply
-- statement:
--   The Empty Second Block construction uses the false Equiv apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacquetSubquotientFirstFactorOfEmptySecondBlock.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/InertiaEigenvalues/JacquetSubquotientFirstFactorOfEmptySecondBlock.lean#L25-L26

import Mathlib
import Definitions.hex_e3.hex_8c.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsLiftOfMemKO
import Definitions.hex_aa.hex_46.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_GoodIdempotentFixesOfOnlySeriesOfLabelActs
import Definitions.hex_9a.hex_61.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__DepthZeroInertia_36e5d1c092e6294f
import Definitions.hex_38.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_JacquetSubquotientFirstFactorOfEmptySecondBlock
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.PRep GlobalTheory.SmGL GlobalTheory.SplitWeil GlobalTheory.SplitRead GlobalTheory.PendOf GlobalTheory.LevelType
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.EmptySecondBlock
variable {R : Type} [CommRing R] {t : ℕ} {c : Bool → ℕ}

theorem GlobalTheory.EmptySecondBlock.falseEquiv_apply (f : (Σ j, Fin (c j)) ≃ Fin t) (hc : c true = 0) (i : Fin (c false)) :
    falseEquiv f hc i = f ⟨false, i⟩ := by sorry

attribute [defeq] GlobalTheory.EmptySecondBlock.falseEquiv_apply
