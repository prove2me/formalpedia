-- Prove2me | Theorems.hex_68.hex_6a.Thm_P2M_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_sz_X___ge_b628166933d8
-- name    : P2M_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_sz_X___ge_b628166933d8
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T04:06:58.499211+00:00
-- url     : https://prove2.me/theorems/686aa088-ba79-5781-9fa8-f98a26e7f30a
-- title:
--   P2 M Formalism Main Notions Weil Jacquet Shalika Law Proof sz X   ge b628166933d8: P2 M Formalism Main Notions Weil Jacquet Shalika Law Proof sz X   ge b628166933d8
-- statement:
--   The P2 M Formalism Main Notions Weil Jacquet Shalika Law Proof sz X   ge b628166933d8 construction uses the P2 M Formalism Main Notions Weil Jacquet Shalika Law Proof sz X   ge b628166933d8 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AdmissibleIntegers/FirstTermSizeBound.lean#L193-L205
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/GrowthBounds/AdmissibleIntegers/FirstTermSizeBound.lean#L193-L205

import Definitions.hex_ec.hex_89.Def_Formalism_SharpRestriction_GrowthBounds_WeilJacquetShalikaLaw
import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_GrowthBounds_AdmissibleIntegers_FirstTermSizeBound
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped BigOperators
open NumberField IsDedekindDomain Formalism.FrobeniusOrbits Formalism.BasicNotions Formalism.BasicNotions.DV Formalism.MainNotions.G Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw
open Formalism Formalism.MainNotions Formalism.MainNotions.WeilJacquetShalikaLaw Formalism.MainNotions.WeilJacquetShalikaLaw.Proof

theorem P2M_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_sz_X___ge_b628166933d8 (s : Scale) (R : Ranks) : Real.exp 1 ≤ s.X'' R.n := by sorry

alias «Formalism».«MainNotions».«WeilJacquetShalikaLaw».«Proof».«sz_X''_ge» := P2M_Formalism_MainNotions_WeilJacquetShalikaLaw_Proof_sz_X___ge_b628166933d8
