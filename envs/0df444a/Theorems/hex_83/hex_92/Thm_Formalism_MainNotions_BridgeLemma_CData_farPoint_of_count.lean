-- Prove2me | Theorems.hex_83.hex_92.Thm_Formalism_MainNotions_BridgeLemma_CData_farPoint_of_count
-- name    : Formalism.MainNotions.BridgeLemma.CData.farPoint_of_count
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T18:53:12.383127+00:00
-- url     : https://prove2.me/theorems/83929a95-ec51-5d0f-a835-7768ba34a352
-- title:
--   CData: far Point of count
-- statement:
--   The CData construction uses the far Point of count property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L619-L656
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L619-L656

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
import Theorems.hex_93.hex_0e.Thm_Formalism_NormUnitaryCountingLemmas_Final_h1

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
open MeasureTheory NumberField Matrix Finset
open scoped InnerProductSpace ComplexOrder ENNReal
open Formalism.MainNotions.S Formalism.MainNotions.PlaceDegreeData
attribute [instance] CData.hN CData.hI CData.hC CData.sN CData.sI CData.sC CData.sf
open Formalism.MainNotions.BridgeLemma.CData
variable (X : CData)
open Classical

theorem Formalism.MainNotions.BridgeLemma.CData.farPoint_of_count (D : Formalism.BasicNotions.D7) (hdec : DiscreteSeriesDecayBound D) {n₀ : ℕ} {A : ℝ} (hX : X.HypB n₀ A) (h1 : X.GapAboveThreeHalvesPower)
    (hE : X.LowProj) {q₀ : ℕ} (hq : ∀ v, q0At X.I v = q₀) (hq1 : 1 ≤ q₀) {Ac B εN : ℝ} {Mod : Set X.I.GA}
    (hAc : 0 ≤ Ac) (hB : 0 ≤ B) (hε : 0 < εN) (hεq : εN * Real.sqrt (2 * (q₀ : ℝ)) ≤ 1) (hBε : B * εN ≤ 1)
    (h32 : 32 * B ≤ X.h * εN) (h16 : 16 ≤ X.h * εN ^ 2) (hcnt : X.FarCount Ac B Mod) :
    X.FarPoint εN (Ac * 4 ^ Fintype.card (InfinitePlace X.I.F) * (2 * Fintype.card (InfinitePlace X.I.F)) *
      Real.exp (-(X.h * εN ^ 2 / 16))) Mod := by sorry
