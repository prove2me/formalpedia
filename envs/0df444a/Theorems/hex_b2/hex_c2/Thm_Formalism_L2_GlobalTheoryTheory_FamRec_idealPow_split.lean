-- Prove2me | Theorems.hex_b2.hex_c2.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_idealPow_split
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.idealPow_split
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T12:43:35.835787+00:00
-- url     : https://prove2.me/theorems/b2c2fcad-8c5a-57a7-99a0-2fdbb44b1fd3
-- title:
--   Fam Rec: ideal Pow split
-- statement:
--   The Fam Rec construction uses the ideal Pow split property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L671-L677
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L671-L677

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

theorem Formalism.L2.GlobalTheoryTheory.FamRec.idealPow_split (w : slopeLatticeData.FinPl K) (τ : slopeLatticeData.FinPl K →₀ ℤ) :
    slopeLatticeData.idealPow τ = (w.1 : FI) ^ (τ w) * slopeLatticeData.idealPow (τ.erase w) := by sorry
