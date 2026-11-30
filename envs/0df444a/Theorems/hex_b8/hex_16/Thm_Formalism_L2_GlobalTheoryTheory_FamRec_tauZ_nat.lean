-- Prove2me | Theorems.hex_b8.hex_16.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_tauZ_nat
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.tauZ_nat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T12:41:13.076826+00:00
-- url     : https://prove2.me/theorems/b816014c-1b45-5dbe-8fed-a39a83ac573e
-- title:
--   Fam Rec: tau Z nat
-- statement:
--   The Fam Rec construction uses the tau Z nat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L131-L138
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L131-L138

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
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D)

theorem Formalism.L2.GlobalTheoryTheory.FamRec.tauZ_nat (hτ : TauNat L) (z : slopeLatticeData.FinPl D.what₂.LL) :
    (tauZ L z : ℝ) = (D.what₂.places.ramIdx (plB D z) : ℝ) * L.tau (plB D z) := by sorry
