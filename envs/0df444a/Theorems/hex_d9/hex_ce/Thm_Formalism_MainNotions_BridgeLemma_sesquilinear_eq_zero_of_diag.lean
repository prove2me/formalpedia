-- Prove2me | Theorems.hex_d9.hex_ce.Thm_Formalism_MainNotions_BridgeLemma_sesquilinear_eq_zero_of_diag
-- name    : Formalism.MainNotions.BridgeLemma.sesquilinear_eq_zero_of_diag
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T12:17:07.428733+00:00
-- url     : https://prove2.me/theorems/d9ce441d-74fe-4658-a7a3-c2cf2a0e6a4a
-- title:
--   Bridge Lemma: sesquilinear eq zero of diag
-- statement:
--   The Bridge Lemma construction uses the sesquilinear eq zero of diag property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionConvolutionIdentity.lean#L13-L23
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionConvolutionIdentity.lean#L13-L23

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_65.hex_43.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionConvolutionIdentity
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open MeasureTheory
open scoped InnerProductSpace ComplexOrder ENNReal

theorem Formalism.MainNotions.BridgeLemma.sesquilinear_eq_zero_of_diag {V : Type*} [AddCommGroup V] [Module ℂ V] (q : V → V → ℂ)
    (a1 : ∀ x x' y, q (x + x') y = q x y + q x' y) (s1 : ∀ (c : ℂ) x y, q (c • x) y = c * q x y)
    (a2 : ∀ x y y', q x (y + y') = q x y + q x y')
    (s2 : ∀ (c : ℂ) x y, q x (c • y) = (starRingEnd ℂ) c * q x y)
    (h0 : ∀ x, q x x = 0) (x y : V) : q x y = 0 := by sorry
