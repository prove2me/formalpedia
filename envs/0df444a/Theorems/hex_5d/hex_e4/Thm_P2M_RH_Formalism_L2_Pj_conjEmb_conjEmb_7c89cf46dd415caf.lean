-- Prove2me | Theorems.hex_5d.hex_e4.Thm_P2M_RH_Formalism_L2_Pj_conjEmb_conjEmb_7c89cf46dd415caf
-- name    : P2M_RH_Formalism_L2_Pj_conjEmb_conjEmb_7c89cf46dd415caf
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-29T08:34:55.739484+00:00
-- url     : https://prove2.me/theorems/5de4d6af-b41b-5079-91f5-e5048073f668
-- title:
--   P2 M RH Formalism L2 Pj conj Emb conj Emb 7c89cf46dd415caf: P2 M RH Formalism L2 Pj conj Emb conj Emb 7c89cf46dd415caf
-- statement:
--   The P2 M RH Formalism L2 Pj conj Emb conj Emb 7c89cf46dd415caf construction uses the P2 M RH Formalism L2 Pj conj Emb conj Emb 7c89cf46dd415caf property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/UnifFrDet.lean#L56-L58
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/ProjectiveLattices/UnifFrDet.lean#L56-L58

import Definitions.hex_27.hex_b4.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifGam
import Definitions.hex_88.hex_33.Def_Formalism_LocalToGlobal_ProjectiveLattices_UnifFrDet
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Pj
open NumberField IsDedekindDomain ReciprocityTheory.ChartRestriction.G.Geo.Tor ReciprocityTheory.ChartRestriction.G.FD Formalism.BasicNotions Formalism.MainNotions Formalism.BasicNotions.TH Formalism.L2.Theta
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open scoped Matrix ComplexConjugate
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable {E : Type} [Field E] [NumberField E] [IsCMField E] {r : ℕ}

theorem P2M_RH_Formalism_L2_Pj_conjEmb_conjEmb_7c89cf46dd415caf (τ : E →+* ℂ) : conjEmb (conjEmb τ) = τ := by sorry

alias «Formalism».«L2».«Pj».«conjEmb_conjEmb» := P2M_RH_Formalism_L2_Pj_conjEmb_conjEmb_7c89cf46dd415caf
