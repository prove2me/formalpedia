-- Prove2me | Theorems.hex_b5.hex_57.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_wUnit_erase
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.wUnit_erase
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T17:19:50.490064+00:00
-- url     : https://prove2.me/theorems/b5572e85-67b0-55f0-88a6-78bd34516e25
-- title:
--   Fam Rec: w Unit erase
-- statement:
--   The Fam Rec construction uses the w Unit erase property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L660-L669
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L660-L669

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

theorem Formalism.L2.GlobalTheoryTheory.FamRec.wUnit_erase (w : slopeLatticeData.FinPl K) (τ : slopeLatticeData.FinPl K →₀ ℤ) : slopeLatticeData.WUnit w.1 (slopeLatticeData.idealPow (τ.erase w)) := by sorry
