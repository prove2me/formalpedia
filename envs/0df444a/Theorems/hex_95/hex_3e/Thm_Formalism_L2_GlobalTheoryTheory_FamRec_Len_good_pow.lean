-- Prove2me | Theorems.hex_95.hex_3e.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_Len_good_pow
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.Len.good_pow
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T19:14:12.603861+00:00
-- url     : https://prove2.me/theorems/953e1423-63c8-56e7-8b0e-7003d2776524
-- title:
--   Len: good pow
-- statement:
--   The Len construction uses the good pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L342-L352
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L342-L352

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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.HN Formalism.LFunctionChainParameters Formalism.HN.DualPolygon
open Formalism.L2.GlobalTheoryTheory.FamRec.Len
variable {K V : Type} [Field K] [NumberField K] [AddCommGroup V] [Module K V] [Module (𝓞 K) V]
  [IsScalarTower (𝓞 K) K V] [FiniteDimensional K V]

theorem Formalism.L2.GlobalTheoryTheory.FamRec.Len.good_pow (w a : slopeLatticeData.FinPl K) (k : ℕ) : Good V w (a.1 ^ k) (if a = w then k else 0) := by sorry
