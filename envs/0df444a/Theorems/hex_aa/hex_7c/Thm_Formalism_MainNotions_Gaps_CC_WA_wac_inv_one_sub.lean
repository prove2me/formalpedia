-- Prove2me | Theorems.hex_aa.hex_7c.Thm_Formalism_MainNotions_Gaps_CC_WA_wac_inv_one_sub
-- name    : Formalism.MainNotions.Gaps.CC.WA.wac_inv_one_sub
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T20:02:38.368155+00:00
-- url     : https://prove2.me/theorems/aa7ce39a-df48-5922-b332-5d4231ecf31f
-- title:
--   WA: wac inv one sub
-- statement:
--   The WA construction uses the wac inv one sub property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountGenIn.lean#L84-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GenusPolyhedralBounds/RelativeIndexClassSets/ClassCountGenIn.lean#L84-L128

import Mathlib
import Definitions.hex_1c.hex_5e.Def_Formalism_SatakeDualWeyl_StatementC
import Definitions.hex_b3.hex_c0.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelv
import Definitions.hex_04.hex_38.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_Levelaf
import Definitions.hex_26.hex_81.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_CsApprox
import Definitions.hex_1d.hex_42.Def_Formalism_SatakeDualWeyl_AdelicIwasawaHecke_InclusionInjective
import Definitions.hex_c5.hex_de.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountConv
import Definitions.hex_bc.hex_f7.Def_Formalism_SharpRestriction_GenusPolyhedralBounds_RelativeIndexClassSets_ClassCountGenIn
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Matrix
open Formalism Formalism.MainNotions Formalism.MainNotions.Gaps Formalism.MainNotions.Gaps.CC Formalism.MainNotions.Gaps.CC.WA
open Formalism.UG
variable {A : Type} [CommRing A] {n : Type} [Fintype n] [DecidableEq n]

theorem Formalism.MainNotions.Gaps.CC.WA.wac_inv_one_sub (S : Subring A) (c : A) (hc : c ∈ S)
    (hjac : ∀ s ∈ S, ∃ t ∈ S, (1 + c * s) * t = 1) {N : Matrix n n A} (hN : WacSm S c N) :
    ∃ W' : Matrix n n A, (∀ i j, W' i j ∈ S) ∧ (1 - N) * W' = 1 := by sorry
