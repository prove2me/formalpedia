-- Prove2me | Theorems.hex_87.hex_b7.Thm_GlobalTheory_Eis_IsEisExt_isMerExt
-- name    : GlobalTheory.Eis.IsEisExt.isMerExt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T09:08:40.131288+00:00
-- url     : https://prove2.me/theorems/87b70b5d-465d-5fc3-b8cd-08128f2415d0
-- title:
--   Is Eis Ext: is Mer Ext
-- statement:
--   The Is Eis Ext construction uses the is Mer Ext property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EisValueAtIffEisPoleLE.lean#L143-L144
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/Foundations/EisValueAtIffEisPoleLE.lean#L143-L144

import Mathlib
import Definitions.hex_32.hex_34.Def_Development_AbelianVarietyTheory_Definitions_Foundations_MemL2OfBoundedContinuousInvariant
import Definitions.hex_fc.hex_ed.Def_Development_AbelianVarietyTheory_Definitions_Foundations_T2SpaceAdeleRing
import Definitions.hex_4a.hex_04.Def_Development_AbelianVarietyTheory_Definitions_Foundations_NotIsSplitOfIsInertAt
import Definitions.hex_e7.hex_43.Def_Development_AbelianVarietyTheory_Definitions_Foundations_IsRestrictedProdFinAwayIffIsProdMeasureFinAway
import Definitions.hex_46.hex_50.Def_Development_AbelianVarietyTheory_Definitions_Foundations_AnalyticOnNhdTsumNpow
import Definitions.hex_52.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Foundations_EisValueAtIffEisPoleLE
import Theorems.hex_bc.hex_45.Thm_GlobalTheory_Cont_IsHolExt_isMerExt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.Eis
open scoped NNReal ENNReal ComplexConjugate
open Filter Topology Set MeasureTheory Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.L2.Theta Formalism.L2.Pj GlobalTheory.AutomorphicL2Unitary GlobalTheory.Doubling GlobalTheory.Cont
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7} (V : HSp D)
variable {V} {a : GL (Fin V.rank) (AE D)} {μ : (AE D)ˣ →* Circle}
variable {Φ Ψ E : ℂ → GA D (dblSp V) → ℂ} {φ ψ : GA D (dblSp V) → ℂ} {U : Set ℂ} {s s₀ : ℂ} {n : ℤ} {k : ℕ}

theorem GlobalTheory.Eis.IsEisExt.isMerExt (h : IsEisExt V Φ U E) (g : GA D (dblSp V)) : IsMerExt (eisSer V Φ g) U (E · g) := by sorry
