-- Prove2me | Theorems.hex_64.hex_e7.Thm_Formalism_L2_G_Model_dw_pow
-- name    : Formalism.L2.G.Model.dw_pow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-28T18:38:48.854171+00:00
-- url     : https://prove2.me/theorems/64e70d7e-df83-532e-9079-de2bc2ecd9b7
-- title:
--   Model: dw pow
-- statement:
--   The Model construction uses the dw pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/LetterB.lean#L167-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/GroupLattices/FockModels/FlatModels/LetterB.lean#L167-L181

import Definitions.hex_73.hex_90.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_Letter
import Definitions.hex_95.hex_e4.Def_Formalism_LocalToGlobal_GroupLattices_FockModels_FlatModels_LetterB
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.G Formalism.L2.G.Model
open Formalism.MainNotions.G Formalism.GradedWeylDivisibility Formalism.MainNotions.G.LatticeSystems

theorem Formalism.L2.G.Model.dw_pow {R : Type} [CommRing R] {r n : ℕ} {ν : Fin n → ℕ} {f : MvPolynomial (Fin r × Fin n) R}
    (hf : f ∈ dualWeyl R r n ν) (a : ℕ) : f ^ a ∈ dualWeyl R r n (a • ν) := by sorry
