-- Prove2me | Theorems.hex_c4.hex_2e.Thm_Formalism_IndefR_NX_isConjPl_conjPl
-- name    : Formalism.IndefR.NX.isConjPl_conjPl
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T06:28:46.121412+00:00
-- url     : https://prove2.me/theorems/c42ecebb-3b59-5271-8f77-99d9110efde8
-- title:
--   NX: is Conj Pl conj Pl
-- statement:
--   The NX construction uses the is Conj Pl conj Pl property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/DisjointSplitLevelPlaces.lean#L136-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/DoubleCosetOperators/DisjointSplitLevelPlaces.lean#L136-L138

import Definitions.hex_49.hex_83.Def_Formalism_LocalToGlobal_IndefiniteReal_DatumVec
import Definitions.hex_0c.hex_4f.Def_Formalism_LocalToGlobal_IndefiniteReal_SubgroupCharExtensionOneApply
import Definitions.hex_ff.hex_51.Def_Formalism_LocalToGlobal_Divisibility_DefGroupLemmas
import Definitions.hex_dc.hex_49.Def_Formalism_LocalToGlobal_IndefiniteReal_DoubleCosetOperators_DisjointSplitLevelPlaces
import Theorems.hex_48.hex_b0.Thm_Formalism_L2_DIV_isConjPl_conjPl

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta MeasureTheory IsDedekindDomain NumberField Matrix
open Formalism.IndefR.Datum Formalism.IndefR.Lev
open scoped TensorProduct ComplexOrder
open Classical
open Formalism Formalism.IndefR Formalism.IndefR.NX
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {D : D7}

theorem Formalism.IndefR.NX.isConjPl_conjPl (PP : Formalism.L2.DIV.Pl D.host.E) : IsConjPl (D := D) PP (Formalism.L2.DIV.conjPl PP) := by sorry
