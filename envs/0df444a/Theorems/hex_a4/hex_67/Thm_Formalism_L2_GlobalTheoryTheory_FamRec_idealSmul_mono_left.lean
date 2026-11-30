-- Prove2me | Theorems.hex_a4.hex_67.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_idealSmul_mono_left
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.idealSmul_mono_left
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T17:19:33.295409+00:00
-- url     : https://prove2.me/theorems/a4670bf6-a853-532b-b644-fd6543c573f4
-- title:
--   Fam Rec: ideal Smul mono left
-- statement:
--   The Fam Rec construction uses the ideal Smul mono left property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L648-L652
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L648-L652

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V]
local notation "FI" => FractionalIdeal (nonZeroDivisors (𝓞 K)) K
omit [IsScalarTower (𝓞 K) K V]

theorem Formalism.L2.GlobalTheoryTheory.FamRec.idealSmul_mono_left {I J : Submodule (𝓞 K) K} (h : I ≤ J) (L : Submodule (𝓞 K) V) :
    HermitianLatticesTheory.idealSmul I L ≤ HermitianLatticesTheory.idealSmul J L := by sorry
