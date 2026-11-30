-- Prove2me | Theorems.hex_5d.hex_18.Thm_GlobalTheory_IndefiniteRowSideFullHecke_PeriodLatticeAgreement_scale_latt
-- name    : GlobalTheory.IndefiniteRowSideFullHecke.PeriodLatticeAgreement.scale_latt
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:06:23.890771+00:00
-- url     : https://prove2.me/theorems/5d18033e-697d-5958-b803-887ffd3073d2
-- title:
--   Period Lattice Agreement: scale latt
-- statement:
--   The Period Lattice Agreement construction uses the scale latt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/PeriodLatticeAgreement.lean#L55-L62
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/BlockTheory/GlobalSignature/PeriodLatticeAgreement.lean#L55-L62

import Mathlib
import Definitions.hex_04.hex_0a.Def_Formalism_SharpRestriction_GlobalSchurBounds_GeneralLinearActions_IsDiscriminantTwelfthRootOfIdealLattice
import Definitions.hex_cf.hex_fc.Def_Development_AbelianVarietyTheory_BlockTheory_GlobalSignature_PeriodLatticeAgreement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.IndefiniteRowSideFullHecke GlobalTheory.IndefiniteRowSideFullHecke.PeriodLatticeAgreement
open Formalism.MainNotions.TaylorLogMetric
open scoped UpperHalfPlane

theorem GlobalTheory.IndefiniteRowSideFullHecke.PeriodLatticeAgreement.scale_latt (c ω₁ τ : ℂ) : scale c (latt ω₁ τ) = latt (c * ω₁) τ := by sorry
