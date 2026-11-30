-- Prove2me | Theorems.hex_d8.hex_82.Thm_Formalism_L2_Forms_Frames_IsON_tr
-- name    : Formalism.L2.Forms.Frames.IsON.tr
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-27T19:35:56.237384+00:00
-- url     : https://prove2.me/theorems/d88246fc-7142-47c4-aa2a-6566b6088280
-- title:
--   Is ON: tr
-- statement:
--   The Is ON construction uses the tr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/FramesLemmas.lean#L19-L25
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/HermitianForms/FramesLemmas.lean#L19-L25

import Definitions.hex_b8.hex_3f.Def_Formalism_LocalToGlobal_HermitianForms_TiedStep
import Definitions.hex_09.hex_4a.Def_Formalism_LocalToGlobal_HermitianForms_FramesLemmas
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Forms
open Formalism.BasicNotions NumberField IsDedekindDomain Matrix Formalism.UG
variable {ι : Type} [Fintype ι] {n : ℕ} {G : ι → Matrix (Fin n) (Fin n) ℂ}

theorem Formalism.L2.Forms.Frames.IsON.tr {y : Frames G} (hy : y.IsON) (g : ι → Matrix (Fin n) (Fin n) ℂ) (hg : ∀ τ, IsUnit (g τ).det)
    (hu : ∀ τ, (g τ)ᴴ * G τ * g τ = G τ) : (y.tr g hg).IsON := by sorry
