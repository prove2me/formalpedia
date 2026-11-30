-- Prove2me | Theorems.hex_92.hex_9d.Thm_Formalism_L2_castMtInv_mem
-- name    : Formalism.L2.castMtInv_mem
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T18:52:44.458232+00:00
-- url     : https://prove2.me/theorems/929d9252-4535-5419-979c-7a8f1ac28f33
-- title:
--   L2: cast Mt Inv mem
-- statement:
--   The L2 construction uses the cast Mt Inv mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverEta.lean#L212-L216
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/CoverEta.lean#L212-L216

import Definitions.hex_36.hex_6c.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverThm
import Definitions.hex_f4.hex_0d.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverLen
import Definitions.hex_20.hex_b1.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_CoverEta
import Theorems.hex_ed.hex_f1.Thm_Formalism_GradedWeylDivisibility_CoeffHom_gen

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions Module Module.End
open Formalism Formalism.L2
variable {D : D7} {M : MtFam D}

theorem Formalism.L2.castMtInv_mem {j : ℕ} {w : D.what₂.places.Pl} {i : D.nd.Loc} (h : i ∈ D.nd.locs j w)
    (y : D.what₂.MtL (D.what₂.muTw w) j) :
    D.what₂.jMt (D.nd.mu i) (D.nd.j i) (castMtInv D h y) ∈ (D.what₂.MtLat (D.nd.mu i) (D.nd.j i)).gen ↔
      D.what₂.jMt (D.what₂.muTw w) j y ∈ (D.what₂.MtLat (D.what₂.muTw w) j).gen := by sorry
