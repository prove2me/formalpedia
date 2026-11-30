-- Prove2me | Theorems.hex_9f.hex_8f.Thm_Formalism_MainNotions_LeviCoordinates_rrk_Psi_supp
-- name    : Formalism.MainNotions.LeviCoordinates.rrk_Psi_supp
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T20:39:19.027109+00:00
-- url     : https://prove2.me/theorems/9f8f99c7-b0ef-5c1e-b272-1f09569a65b3
-- title:
--   Levi Coordinates: rrk Psi supp
-- statement:
--   The Levi Coordinates construction uses the rrk Psi supp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/KernelDiagonalOfDecayThreshold.lean#L53-L73
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/UnimodularSchurMeasures/KernelDiagonalOfDecayThreshold.lean#L53-L73

import Definitions.hex_64.hex_e9.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfAbsoluteConvergence
import Definitions.hex_c3.hex_8b.Def_Formalism_FlagUnipotentLattices_KappaAssemblyOf
import Definitions.hex_48.hex_b7.Def_Formalism_SharpRestriction_CuspSpanNormBounds_UnimodularSchurMeasures_KernelDiagonalOfDecayThreshold
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.LeviCoordinates
open MeasureTheory NumberField Set TopologicalSpace
open scoped InnerProductSpace ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData Formalism.MainNotions.BridgeLemma

theorem Formalism.MainNotions.LeviCoordinates.rrk_Psi_supp (X : CData) (he : ∀ x, X.e x ≠ 0 → x ∈ X.I.Kset) (z : X.I.GA)
    (hz : rrk_Psi (X.I.muA X.μf) X.φ z ≠ 0) : z.2 ∈ X.I.Kset := by sorry
