-- Prove2me | Theorems.hex_da.hex_de.Thm_Formalism_L2_Col_castW_anti
-- name    : Formalism.L2.Col.castW_anti
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T11:00:15.87715+00:00
-- url     : https://prove2.me/theorems/dadea5cf-49da-57c5-a692-b694b7c6cc38
-- title:
--   Col: cast W anti
-- statement:
--   The Col construction uses the cast W anti property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/SummandSlopeAtDecoratedLattice.lean#L73-L76
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/SummandSlopeAtDecoratedLattice.lean#L73-L76

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_6e.hex_44.Def_Formalism_GL3MeanSquares_TraceIntegralityResults
import Definitions.hex_c4.hex_1b.Def_Formalism_LocalToGlobal_Columns_SummandSlopeAtDecoratedLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Module
open scoped Matrix ComplexOrder
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality

theorem Formalism.L2.Col.castW_anti {n κ : ℕ} (h : κ + 1 = n) (lam : DomWeight n) : Antitone (castW h lam) := by sorry
