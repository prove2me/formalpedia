-- Prove2me | Theorems.hex_cf.hex_7d.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_rk_eq_of_commens
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.rk_eq_of_commens
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T12:55:39.49765+00:00
-- url     : https://prove2.me/theorems/cf7de7cc-5137-5693-8d24-c95b3adf1e0c
-- title:
--   Fam Rec: rk eq of commens
-- statement:
--   The Fam Rec construction uses the rk eq of commens property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L783-L787
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L783-L787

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
variable {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D)

theorem Formalism.L2.GlobalTheoryTheory.FamRec.rk_eq_of_commens (hτ : TauNat L) (hC : Commens L) (hNI : ∀ u, L.NuLat u ≤ itD L u) (u : D.what₂.Word) :
    rkK (L.NuLat u) = rkK (DV.MramL D u) := by sorry
