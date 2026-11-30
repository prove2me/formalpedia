-- Prove2me | Theorems.hex_73.hex_af.Thm_Formalism_MainNotions_BridgeLemma_cartan_distance_eq_zero_of_definite
-- name    : Formalism.MainNotions.BridgeLemma.cartan_distance_eq_zero_of_definite
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T06:11:32.713441+00:00
-- url     : https://prove2.me/theorems/73af47f8-bb04-5dfa-bc29-8c2b9e280aeb
-- title:
--   Bridge Lemma: cartan distance eq zero of definite
-- statement:
--   The Bridge Lemma construction uses the cartan distance eq zero of definite property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L782-L822
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/SphericalFunctionIntegrableOfLocal.lean#L782-L822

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

theorem Formalism.MainNotions.BridgeLemma.cartan_distance_eq_zero_of_definite {n : ℕ} {ε : Fin n → Bool} (h0 : min (pOf ε) (qOf ε) = 0) (g : Formalism.REAL.UJ ε) : cartanDistance ε g = 0 := by sorry
