-- Prove2me | Theorems.hex_79.hex_b2.Thm_Formalism_L2_GlobalTheoryTheory_Br_mulLat_one
-- name    : Formalism.L2.GlobalTheoryTheory.Br.mulLat_one
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T20:16:48.792477+00:00
-- url     : https://prove2.me/theorems/79b215ac-eee2-5fb7-927e-d2016827244d
-- title:
--   Br: mul Lat one
-- statement:
--   The Br construction uses the mul Lat one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/DualLStable.lean#L9-L14
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GlobalTheory/BlockActions/DualLStable.lean#L9-L14

import Definitions.hex_79.hex_99.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_StabiliserBijectiveOfFinite
import Definitions.hex_a8.hex_81.Def_Formalism_LocalToGlobal_GlobalTheory_BlockActions_DualLStable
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
open Formalism.BasicNotions Formalism.L2.Forms NumberField Formalism.UG Matrix

theorem Formalism.L2.GlobalTheoryTheory.Br.mulLat_one {E : Type} [Field E] [NumberField E] {n : ℕ} (L : Submodule (𝓞 E) (Fin n → E)) :
    mulLat (1 : Matrix (Fin n) (Fin n) E) L = L := by sorry
