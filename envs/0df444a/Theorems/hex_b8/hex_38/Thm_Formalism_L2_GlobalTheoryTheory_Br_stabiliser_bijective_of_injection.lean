-- Prove2me | Theorems.hex_b8.hex_38.Thm_Formalism_L2_GlobalTheoryTheory_Br_stabiliser_bijective_of_injection
-- name    : Formalism.L2.GlobalTheoryTheory.Br.stabiliser_bijective_of_injection
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T15:32:46.525382+00:00
-- url     : https://prove2.me/theorems/b838dfed-2cd5-5361-83ee-29e021a711b6
-- title:
--   Br: stabiliser bijective of injection
-- statement:
--   The Br construction uses the stabiliser bijective of injection property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/StabiliserBijectiveOfInjection.lean#L14-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/StabiliserBijectiveOfInjection.lean#L14-L20

import Definitions.hex_51.hex_b2.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_ClassMapEstimateOfPartial
import Definitions.hex_d0.hex_a9.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_StabiliserBijectiveOfInjection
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
open Formalism Formalism.L2 Formalism.L2.GlobalTheoryTheory Formalism.L2.GlobalTheoryTheory.Br
open Formalism.BasicNotions Formalism.L2.Forms

theorem Formalism.L2.GlobalTheoryTheory.Br.stabiliser_bijective_of_injection
    (h : ∀ (D : D7) (u : D.what₂.Word) (Ch : ℕ → Type) (chOf : ∀ i, (D.mem u).C.cls i → Ch i), FormsTiedSym D u Ch chOf →
      ∀ c, ∃ g : (D.mem u).C.stab D.R.m ((D.fm u).til c) → (D.fm u).stabilizer₂ c, Function.Injective g) :
    StabiliserMapBijective := by sorry
