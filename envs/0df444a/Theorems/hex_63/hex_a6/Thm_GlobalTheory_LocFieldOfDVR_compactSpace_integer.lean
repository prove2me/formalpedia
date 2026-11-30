-- Prove2me | Theorems.hex_63.hex_a6.Thm_GlobalTheory_LocFieldOfDVR_compactSpace_integer
-- name    : GlobalTheory.LocFieldOfDVR.compactSpace_integer
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T00:32:16.681445+00:00
-- url     : https://prove2.me/theorems/63a6acea-a22c-5e2f-8f30-047a13761e61
-- title:
--   Loc Field Of DVR: compact Space integer
-- statement:
--   The Loc Field Of DVR construction uses the compact Space integer property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsNonarchimedeanLocalField.lean#L103-L122
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FlagMeasures/ExistsIsNonarchimedeanLocalField.lean#L103-L122

import Mathlib
import Definitions.hex_5a.hex_da.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_MemRiemannRochSpaceIffRegularAtEverywhere
import Definitions.hex_db.hex_74.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_ExistsIsNonarchimedeanLocalField
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open ValuativeRel Formalism.MainNotions.S Formalism.MainNotions.S.Loc GlobalTheory.HL GlobalTheory.IndefiniteRowSideFullHecke.FrameCoefficientData GlobalTheory.NonGenericCompare
open scoped Pointwise ENNReal Classical
noncomputable section
open GlobalTheory GlobalTheory.LocFieldOfDVR
open IsDedekindDomain IsDedekindDomain.HeightOneSpectrum Topology
open scoped WithZero
variable {o F : Type} [CommRing o] [IsDomain o] [IsDiscreteValuationRing o] [Field F] [Algebra o F]
  [IsFractionRing o F]

theorem GlobalTheory.LocFieldOfDVR.compactSpace_integer [IsAdicComplete (IsLocalRing.maximalIdeal o) o]
    [Finite (IsLocalRing.ResidueField o)] :
    letI := valued o F
    CompactSpace (Valued.integer F) := by sorry
