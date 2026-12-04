-- Prove2me | Theorems.hex_88.hex_7a.Thm_Formalism_L2_Col_GFam_wt_eq_card
-- name    : Formalism.L2.Col.GFam.wt_eq_card
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T11:43:23.007026+00:00
-- url     : https://prove2.me/theorems/887a9381-6d05-596f-8f90-18216ec33840
-- title:
--   GFam: wt eq card
-- statement:
--   The GFam construction uses the wt eq card property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FiniteDimensionalForms.lean#L93-L95
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FiniteDimensionalForms.lean#L93-L95

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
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
open Formalism.BasicNotions Formalism.DivisionValues Formalism.L2.DIV Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.HermitianLatticesTheory
open Formalism.L2.Col.GFam
variable {K : Type} [Field K] [NumberField K] [StarRing K] (F : GFam K)

theorem Formalism.L2.Col.GFam.wt_eq_card (h : F.Ok) (c : F.Cl) :
    (F.toCSD h).wt c = Nat.card (MulAction.stabilizer (F.G c.1) (F.rep c)) := by sorry
