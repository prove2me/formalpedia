-- Prove2me | Theorems.hex_b9.hex_17.Thm_Formalism_IndefR_Links_EvTie_dot_eq
-- name    : Formalism.IndefR.Links.EvTie.dot_eq
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T20:39:57.183243+00:00
-- url     : https://prove2.me/theorems/b917592d-5e82-571f-9285-e5a990e81b45
-- title:
--   Ev Tie: dot eq
-- statement:
--   The Ev Tie construction uses the dot eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/EvTieP.lean#L16-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/IndefiniteReal/EvTieP.lean#L16-L26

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

theorem Formalism.IndefR.Links.EvTie.dot_eq (S : CSD K) (u w : Fin S.dim → K) :
    S.csum (S.I u) (S.I w) = star u ⬝ᵥ S.H *ᵥ w := by sorry
