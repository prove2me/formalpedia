-- Prove2me | Theorems.hex_bc.hex_72.Thm_Formalism_L2_Col_T2_piL_span
-- name    : Formalism.L2.Col.T2.piL_span
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T10:58:15.450596+00:00
-- url     : https://prove2.me/theorems/bc728a3e-a898-58ae-aae6-b24de43d1ab4
-- title:
--   T2: pi L span
-- statement:
--   The T2 construction uses the pi L span property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/SliceIntegralDeltaNeBot.lean#L98-L120
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/Columns/SliceIntegralDeltaNeBot.lean#L98-L120

import Mathlib
import Definitions.hex_bf.hex_77.Def_Formalism_LocalToGlobal_Columns_ToHLatLemmas
import Definitions.hex_6c.hex_39.Def_Formalism_LocalToGlobal_Columns_AtTRank
import Definitions.hex_36.hex_3b.Def_Formalism_LocalToGlobal_Columns_DiamondPreservesRamified
import Definitions.hex_e4.hex_54.Def_Formalism_LocalToGlobal_GlobalTheory_HLatOpsP
import Definitions.hex_03.hex_7b.Def_Formalism_GL3MeanSquares_HookFormulaTorsion_LengthQuotientBoundGeneral
import Definitions.hex_12.hex_d6.Def_Formalism_LocalToGlobal_Columns_SliceIntegralDeltaNeBot
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField ComplexOrder IsDedekindDomain
open scoped Matrix Kronecker
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Col
open Formalism.BasicNotions Formalism.HN Formalism.HermitianLatticesTheory Formalism.L2.GlobalTheoryTheory.HLatOps Formalism.L2.DIV Formalism.LFunctionChainParameters.LLcv
open Formalism.L2.Col.T2
variable {R V : Type} [CommRing R] [AddCommGroup V] [Module R V]
variable {β : Type} [Fintype β]

theorem Formalism.L2.Col.T2.piL_span [DecidableEq β] {γ : Type} (e : γ → V) :
    piL β (Submodule.span R (Set.range e)) =
      Submodule.span R (Set.range fun p : β × γ => (Pi.single p.1 (e p.2) : β → V)) := by sorry
