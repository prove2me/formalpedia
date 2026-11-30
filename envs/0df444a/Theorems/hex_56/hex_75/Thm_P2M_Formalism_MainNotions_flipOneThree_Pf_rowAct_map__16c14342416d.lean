-- Prove2me | Theorems.hex_56.hex_75.Thm_P2M_Formalism_MainNotions_flipOneThree_Pf_rowAct_map__16c14342416d
-- name    : P2M_Formalism_MainNotions_flipOneThree_Pf_rowAct_map__16c14342416d
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:07:01.40827+00:00
-- url     : https://prove2.me/theorems/5675cf77-e5f3-578b-83d1-72e182480a86
-- title:
--   P2 M Formalism Main Notions flip One Three Pf row Act map  16c14342416d: P2 M Formalism Main Notions flip One Three Pf row Act map  16c14342416d
-- statement:
--   The P2 M Formalism Main Notions flip One Three Pf row Act map  16c14342416d construction uses the P2 M Formalism Main Notions flip One Three Pf row Act map  16c14342416d property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/IsLatticeMapSubIff.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/ColumnSpanDensity/IsLatticeMapSubIff.lean#L25-L33

import Definitions.hex_4b.hex_43.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_RingIndep
import Definitions.hex_fd.hex_32.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_MemColSpanIff
import Definitions.hex_84.hex_5f.Def_Formalism_SharpRestriction_GrowthBounds_ColumnSpanDensity_IsLatticeMapSubIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.flipOneThree Formalism.MainNotions.flipOneThree.Pf
open Formalism.MainNotions.G Formalism.MainNotions.flipOneThree Formalism.GradedWeylDivisibility MvPolynomial
variable {A B : Type*} [CommRing A] [CommRing B] (φ : A →+* B)

theorem P2M_Formalism_MainNotions_flipOneThree_Pf_rowAct_map__16c14342416d {r n : ℕ} (g : Matrix (Fin r) (Fin r) A) (f : MvPolynomial (Fin r × Fin n) A) :
    rowAct B (g.map φ) (map φ f) = map φ (rowAct A g f) := by sorry

alias «Formalism».«MainNotions».«flipOneThree».«Pf».«rowAct_map'» := P2M_Formalism_MainNotions_flipOneThree_Pf_rowAct_map__16c14342416d
