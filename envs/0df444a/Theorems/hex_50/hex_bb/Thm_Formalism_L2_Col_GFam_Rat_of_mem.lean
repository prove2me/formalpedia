-- Prove2me | Theorems.hex_50.hex_bb.Thm_Formalism_L2_Col_GFam_Rat_of_mem
-- name    : Formalism.L2.Col.GFam.Rat.of_mem
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T11:42:49.221162+00:00
-- url     : https://prove2.me/theorems/50bb2b2b-54a8-5b08-a579-dabf252ab6ef
-- title:
--   Rat: of mem
-- statement:
--   The Rat construction uses the of mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FiniteDimensionalForms.lean#L107-L108
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/FiniteDimensionalForms.lean#L107-L108

import Mathlib
import Definitions.hex_f3.hex_2b.Def_Formalism_LocalToGlobal_Columns_ToHLat
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_ab.hex_35.Def_Formalism_LocalToGlobal_Columns_FiniteDimensionalForms
import Theorems.hex_f6.hex_58.Thm_Formalism_MainNotions_G_KapIDef_mem
import Theorems.hex_c8.hex_d2.Thm_Formalism_ThetaLiftIndependence_ChainScalarLemmas_mem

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

theorem Formalism.L2.Col.GFam.Rat.of_mem [Nonempty F.β] (R : ∀ b, (F.mem b).Rat) : F.Rat := by sorry
