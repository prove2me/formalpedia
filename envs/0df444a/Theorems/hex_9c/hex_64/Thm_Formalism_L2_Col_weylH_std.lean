-- Prove2me | Theorems.hex_9c.hex_64.Thm_Formalism_L2_Col_weylH_std
-- name    : Formalism.L2.Col.weylH_std
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T17:53:12.198298+00:00
-- url     : https://prove2.me/theorems/9c641f76-6ef1-5847-992b-051b03713dd5
-- title:
--   Col: weyl H std
-- statement:
--   The Col construction uses the weyl H std property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/SummandSlopeOfThreeLemmas.lean#L26-L28
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/SummandSlopeOfThreeLemmas.lean#L26-L28

import Mathlib
import Definitions.hex_b1.hex_4b.Def_Formalism_LocalToGlobal_Columns_BrzColLatOneLattice
import Definitions.hex_31.hex_ad.Def_Formalism_LocalToGlobal_Columns_SummandSlopeOfThreeLemmas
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
variable (K : Type) [Field K] [NumberField K] [StarRing K] {n : ℕ}

theorem Formalism.L2.Col.weylH_std (lam : DomWeight n) : weylH K lam (colLat (1 : GL (Fin n) K)) = stdDelH K lam := by sorry
