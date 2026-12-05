-- Prove2me | Theorems.hex_a2.hex_5b.Thm_GlobalTheory_ContraPair_Model_polarizedPair_line_iff
-- name    : GlobalTheory.ContraPair.Model.polarizedPair_line_iff
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T09:44:37.049478+00:00
-- url     : https://prove2.me/theorems/a25bd3e3-5aa5-5f14-8465-a17be39771e7
-- title:
--   Model: polarized Pair line iff
-- statement:
--   The Model construction uses the polarized Pair line iff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/PolarizedPairLineIff.lean#L162-L164
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Definitions/GaloisGeometry/PolarizedPairLineIff.lean#L162-L164

import Mathlib
import Definitions.hex_63.hex_5c.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_DualIsConjByOne
import Definitions.hex_e3.hex_a9.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_SubsingletonRankZero
import Definitions.hex_39.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPolarizedTwistAbsPow
import Definitions.hex_a3.hex_59.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_PolarizedPairLineIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Matrix Formalism.L2.Host GlobalTheory.CuspRep GlobalTheory.GalOfCusp
open GlobalTheory GlobalTheory.ContraPair GlobalTheory.ContraPair.Model
variable {L : Type} [Field L] [NumberField L] [IsCMField L] {a : ℕ}

theorem GlobalTheory.ContraPair.Model.polarizedPair_line_iff (ha : a ≤ 1) (μ : HChar L) (χ : HChar (maximalRealSubfield L)) :
    PolarizedPair (line ha μ) χ ↔ IsPolarized (line ha μ) χ := by sorry
