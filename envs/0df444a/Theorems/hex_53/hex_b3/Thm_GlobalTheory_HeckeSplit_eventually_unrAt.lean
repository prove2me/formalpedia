-- Prove2me | Theorems.hex_53.hex_b3.Thm_GlobalTheory_HeckeSplit_eventually_unrAt
-- name    : GlobalTheory.HeckeSplit.eventually_unrAt
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T10:21:30.731643+00:00
-- url     : https://prove2.me/theorems/53b3d488-4ee2-452c-b6ea-5cda176a0f23
-- title:
--   Hecke Split: eventually unr At
-- statement:
--   The Hecke Split construction uses the eventually unr At property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ContinuousIdeleCharLocalFactorization.lean#L15-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ContinuousIdeleCharLocalFactorization.lean#L15-L33

import Mathlib
import Definitions.hex_c5.hex_78.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DegOneIffSurjective
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_51.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ContinuousIdeleCharLocalFactorization
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain HeckeValGen GlobalTheory.HeckeSplit
open Filter Topology
open GlobalTheory GlobalTheory.HeckeSplit
variable {L : Type} [Field L] [NumberField L]

theorem GlobalTheory.HeckeSplit.eventually_unrAt (χ : Ideles L →* ℂˣ) (hχ : Continuous χ) :
    ∀ᶠ v in Filter.cofinite, UnrAt χ v := by sorry
