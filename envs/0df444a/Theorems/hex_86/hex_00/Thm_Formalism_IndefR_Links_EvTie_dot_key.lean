-- Prove2me | Theorems.hex_86.hex_00.Thm_Formalism_IndefR_Links_EvTie_dot_key
-- name    : Formalism.IndefR.Links.EvTie.dot_key
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:40:39.56834+00:00
-- url     : https://prove2.me/theorems/8600776d-d40d-5a77-a630-cdff479316a6
-- title:
--   Ev Tie: dot key
-- statement:
--   The Ev Tie construction uses the dot key property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/EvTieP.lean#L47-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/EvTieP.lean#L47-L52

import Definitions.hex_41.hex_8f.Def_Formalism_LocalToGlobal_IndefiniteReal_ZeroPartEigenvalueConvention
import Definitions.hex_bb.hex_29.Def_Formalism_LocalToGlobal_IndefiniteReal_EvTieP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Matrix
open scoped Matrix
noncomputable section
open Formalism Formalism.IndefR Formalism.IndefR.Links Formalism.IndefR.Links.EvTie
open Formalism.L2.DIV Formalism.IndefR.Cx
variable {K : Type} [Field K] [NumberField K] [StarRing K] {G : Type} [Group G] [Fintype G] {Pl0 : Type}

theorem Formalism.IndefR.Links.EvTie.dot_key (B : BlockDat K G Pl0) (ℓ : Lvl K G) (Z : Submodule K B.S.Forms) (x : Fin (B.dZ ℓ Z) → K)
    (w : Fin (B.nV ℓ) → K) :
    star ((B.vE ℓ) *ᵥ ((B.zE ℓ Z) *ᵥ x)) ⬝ᵥ B.S.H *ᵥ ((B.vE ℓ) *ᵥ w) =
      star x ⬝ᵥ (((B.vE ℓ * B.zE ℓ Z)ᴴ * B.S.H * B.vE ℓ) *ᵥ w) := by sorry
