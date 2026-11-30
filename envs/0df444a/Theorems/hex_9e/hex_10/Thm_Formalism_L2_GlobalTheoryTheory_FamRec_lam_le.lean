-- Prove2me | Theorems.hex_9e.hex_10.Thm_Formalism_L2_GlobalTheoryTheory_FamRec_lam_le
-- name    : Formalism.L2.GlobalTheoryTheory.FamRec.lam_le
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T06:34:40.56682+00:00
-- url     : https://prove2.me/theorems/9e1069f3-ee69-5261-a7be-d5bacceadb3c
-- title:
--   Fam Rec: lam le
-- statement:
--   The Fam Rec construction uses the lam le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L1559-L1577
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/FamRecP.lean#L1559-L1577

import Definitions.hex_19.hex_08.Def_Formalism_LocalToGlobal_GlobalTheory_FamRec
import Definitions.hex_63.hex_73.Def_Formalism_LocalToGlobal_GlobalTheory_FamRecP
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
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
open Module NumberField IsDedekindDomain Matrix
noncomputable section
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.FamRec
open Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.HN Formalism.LFunctionChainParameters
variable {D : D7} (L : SizeData₂ D) (m : ℕ) (A : Mx D)

theorem Formalism.L2.GlobalTheoryTheory.FamRec.lam_le (hLen : ∀ u w, (famOf L m A).lenR u (plF D w) = (L.lenMN u w : ℝ))
    (hcard : ∀ u, Fintype.card ((D.fm u).lat 0).ι = D.duS u) (u : D.what₂.Word) (hd : 0 < D.duS u) (c : ℝ) (hc : 0 ≤ c)
    (h : ∀ w, D.what₂.places.resChar w = (D.mem u).A.T → (L.lenMN u w : ℝ) ≤ (D.duS u : ℝ) * c) :
    (famOf L m A).lam u ≤ c := by sorry
