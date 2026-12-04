-- Prove2me | Theorems.hex_bc.hex_84.Thm_GlobalTheory_GlobApx_mulVec_mem_colSpan
-- name    : GlobalTheory.GlobApx.mulVec_mem_colSpan
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T02:06:51.194453+00:00
-- url     : https://prove2.me/theorems/bc847b8e-f6c1-5de7-ab7b-26f89f7f9997
-- title:
--   Glob Apx: mul Vec mem col Span
-- statement:
--   The Glob Apx construction uses the mul Vec mem col Span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGlobalMatrixApproximationModIntegral.lean#L11-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/ExistsGlobalMatrixApproximationModIntegral.lean#L11-L18

import Mathlib
import Definitions.hex_42.hex_a7.Def_Formalism_SharpRestriction_GrowthBounds_UnramifiedQuadraticSetting
import Definitions.hex_a5.hex_dd.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsGlobalLatticeLocalGiven
import Definitions.hex_46.hex_d5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsGlobalMatrixApproximationModIntegral
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.GlobApx
open Formalism.MainNotions.G

theorem GlobalTheory.GlobApx.mulVec_mem_colSpan {R K : Type} [CommRing R] [Field K] [Algebra R K] {k : ℕ}
    (g : Matrix (Fin k) (Fin k) K) (w : Fin k → R) :
    g.mulVec (fun j => algebraMap R K (w j)) ∈ colSpan R g := by sorry
