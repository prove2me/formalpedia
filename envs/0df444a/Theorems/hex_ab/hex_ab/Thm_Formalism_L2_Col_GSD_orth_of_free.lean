-- Prove2me | Theorems.hex_ab.hex_ab.Thm_Formalism_L2_Col_GSD_orth_of_free
-- name    : Formalism.L2.Col.GSD.orth_of_free
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:14:21.001154+00:00
-- url     : https://prove2.me/theorems/ababffb9-2764-5727-8fc0-7d432a77948c
-- title:
--   GSD: orth of free
-- statement:
--   The GSD construction uses the orth of free property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrzoPairAtZeroRight.lean#L192-L239
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/BrzoPairAtZeroRight.lean#L192-L239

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
variable {K : Type} [Field K] [NumberField K] [StarRing K] {S : GSD K}

theorem Formalism.L2.Col.GSD.orth_of_free (h : S.Ok) (hf : S.Free) [Nontrivial S.V] [Nonempty S.Cl] (R : S.Rat) (hD : ∀ d, Submodule.IsLattice K (S.Del d)) :
    S.OrthMean h ∧ S.OrthMax h := by sorry
