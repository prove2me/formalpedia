-- Prove2me | Theorems.hex_b1.hex_fd.Thm_Formalism_L2_Col_GSD_brzo_pairAt_zero_right
-- name    : Formalism.L2.Col.GSD.brzo_pairAt_zero_right
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:16:56.686188+00:00
-- url     : https://prove2.me/theorems/b1fd6c5c-d329-5247-9cd6-cd6b7dc770ec
-- title:
--   GSD: brzo pair At zero right
-- statement:
--   The GSD construction uses the brzo pair At zero right property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrzoPairAtZeroRight.lean#L146-L147
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrzoPairAtZeroRight.lean#L146-L147

import Mathlib
import Definitions.hex_b1.hex_4b.Def_Formalism_LocalToGlobal_Columns_BrzColLatOneLattice
import Definitions.hex_d2.hex_3a.Def_Formalism_LocalToGlobal_Columns_BrzoPairAtZeroRight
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
open Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLattices.TraceIntegrality Formalism.HermitianLatticesTheory
variable {K : Type} [Field K] [NumberField K] [StarRing K] (S : GSD K) (h : S.Ok) (hf : S.Free)

theorem Formalism.L2.Col.GSD.brzo_pairAt_zero_right (v : InfinitePlace K) (x : S.V) : S.pairAt v x 0 = 0 := by sorry
