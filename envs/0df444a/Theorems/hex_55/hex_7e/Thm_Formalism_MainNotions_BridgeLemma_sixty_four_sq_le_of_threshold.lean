-- Prove2me | Theorems.hex_55.hex_7e.Thm_Formalism_MainNotions_BridgeLemma_sixty_four_sq_le_of_threshold
-- name    : Formalism.MainNotions.BridgeLemma.sixty_four_sq_le_of_threshold
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-28T19:00:39.377297+00:00
-- url     : https://prove2.me/theorems/557e677c-38b7-59d2-b7ab-d08abeb19005
-- title:
--   Bridge Lemma: sixty four sq le of threshold
-- statement:
--   The Bridge Lemma construction uses the sixty four sq le of threshold property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L726-L732
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L726-L732

import Definitions.hex_c4.hex_28.Def_Formalism_SharpRestriction_CuspSpanNormBounds_PlaceDegreeData
import Definitions.hex_7a.hex_0a.Def_Formalism_FlagUnipotentLattices_HalfDeltaL1Bound
import Definitions.hex_d5.hex_fe.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_SphericalFunctionIntegrableOfLocal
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
open Formalism.HermitianLatticeCounting.S7 (Ydat epsN)

theorem Formalism.MainNotions.BridgeLemma.sixty_four_sq_le_of_threshold {n q f : ℕ} {K L x : ℝ} (hn : 1 ≤ n) (hq : 1 ≤ q) (hf : 1 ≤ f) (hK : 128 ≤ K) (hL : 1 / 2 ≤ L)
    (hx : K * (n : ℝ) ^ 2 * q * f * L ≤ x) : 64 * (n : ℝ) ^ 2 ≤ x := by sorry
