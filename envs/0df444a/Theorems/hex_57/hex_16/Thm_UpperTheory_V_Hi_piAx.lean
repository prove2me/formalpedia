-- Prove2me | Theorems.hex_57.hex_16.Thm_UpperTheory_V_Hi_piAx
-- name    : UpperTheory.V.Hi.piAx
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-29T06:21:10.460787+00:00
-- url     : https://prove2.me/theorems/5716cac8-de37-5152-99c0-926dc233354a
-- title:
--   Hi: pi Ax
-- statement:
--   The Hi construction uses the pi Ax property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/DivMono.lean#L34-L88
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/HeckeAlgebras/OrdinaryHeckeCharacters/DivMono.lean#L34-L88

import Definitions.hex_34.hex_3d.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_TcAnti
import Definitions.hex_19.hex_c1.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_HeckeAlgebras_OrdinaryHeckeCharacters_DivMono
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix UpperTheory.V.Hi

theorem UpperTheory.V.Hi.piAx :
    ∀ (σ : Type) [Finite σ] (G : σ → Type) [∀ v, Group (G v)] (I : ∀ v, Iwa (G v)), (piData I).Ax := by sorry
