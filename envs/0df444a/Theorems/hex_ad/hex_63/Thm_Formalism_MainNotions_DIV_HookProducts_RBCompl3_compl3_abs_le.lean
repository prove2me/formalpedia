-- Prove2me | Theorems.hex_ad.hex_63.Thm_Formalism_MainNotions_DIV_HookProducts_RBCompl3_compl3_abs_le
-- name    : Formalism.MainNotions.DIV.HookProducts.RBCompl3.compl3_abs_le
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-03T20:16:18.205733+00:00
-- url     : https://prove2.me/theorems/ad6373da-ba13-567a-a516-218661b128b4
-- title:
--   RBCompl3: compl3 abs le
-- statement:
--   The RBCompl3 construction uses the compl3 abs le property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/Compl3Record.lean#L23-L44
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/Divisibility/HookProducts/Compl3Record.lean#L23-L44

import Definitions.hex_17.hex_4d.Def_Formalism_SharpRestriction_Divisibility_HookProducts_AbsPhFSubLeOfLe
import Definitions.hex_b8.hex_f5.Def_Formalism_SharpRestriction_ParConsts
import Definitions.hex_17.hex_0f.Def_Formalism_SharpRestriction_ElevenLe
import Definitions.hex_eb.hex_e3.Def_Formalism_SharpRestriction_Divisibility_HookProducts_Compl3Record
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
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.DIV Formalism.MainNotions.DIV.HookProducts Formalism.MainNotions.DIV.HookProducts.RBCompl3
open Formalism.BasicNotions

theorem Formalism.MainNotions.DIV.HookProducts.RBCompl3.compl3_abs_le (D : D7) (L : SizeData₂ D) (Z : DivX D) (Csz M : ℝ) (hM1 : 1 ≤ M)
    (hM : ∀ i < D.R.m, ∀ τ : D.what₂.Tau, L.Sc + wj D (i + 1) τ ≤ M) (u u' : D.what₂.Word) :
    |(DV.hExpl6 D L Z Csz u + (∑ t : D.host.TT, (L.aT t : ℝ)) * Real.log ((D.mem u).A.T : ℝ)) -
      (DV.hExpl6 D L Z Csz u' + (∑ t : D.host.TT, (L.aT t : ℝ)) * Real.log ((D.mem u').A.T : ℝ))| ≤
      (D.R.m : ℝ) * ((D.R.f : ℝ) * ((D.R.k : ℝ) * (L.Sc * (Real.log M + |L.logOm|)))) := by sorry
