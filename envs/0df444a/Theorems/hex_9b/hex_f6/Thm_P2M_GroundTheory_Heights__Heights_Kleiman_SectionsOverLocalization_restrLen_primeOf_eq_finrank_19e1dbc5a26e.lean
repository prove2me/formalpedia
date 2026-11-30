-- Prove2me | Theorems.hex_9b.hex_f6.Thm_P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_restrLen_primeOf_eq_finrank_19e1dbc5a26e
-- name    : P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_restrLen_primeOf_eq_finrank_19e1dbc5a26e
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T23:43:06.35243+00:00
-- url     : https://prove2.me/theorems/9bf68027-9260-501a-8439-7a22b71c606c
-- title:
--   P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization restr Len prime Of eq finrank 19e1dbc5a26e: P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization restr Len prim
-- statement:
--   The P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization restr Len prime Of eq finrank 19e1dbc5a26e construction uses the P2 M Ground Theory Heights  Heights Kleiman Sections Over Localization restr Len prime Of eq finrank 19e1dbc5a26e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RestrLenPrimeOfEqFinrank.lean#L83-L105
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/GroundTheory/HeightsAndTheta/Heights/KleimanAmpleness/RestrLenPrimeOfEqFinrank.lean#L83-L105

import Mathlib
import Definitions.hex_47.hex_ac.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_ImportsRestAlt
import Definitions.hex_7b.hex_75.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RestrLenRestrictSt
import Definitions.hex_08.hex_0b.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_AssemblyBase
import Definitions.hex_24.hex_9e.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_TwistAlg
import Definitions.hex_76.hex_94.Def_GroundTheory_HeightsAndTheta_Heights_FieldsOfNumbers_Assembly
import Definitions.hex_85.hex_ca.Def_GroundTheory_HeightsAndTheta_Heights_KleimanAmpleness_RestrLenPrimeOfEqFinrank
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option maxSynthPendingDepth 1
open GroundTheory GroundTheory.Heights₂ GroundTheory.Heights₂.Heights GroundTheory.Heights₂.Heights.Kleiman GroundTheory.Heights₂.Heights.Kleiman.SectionsOverLocalization
open MvPolynomial Filter
noncomputable section
universe u w
variable {k : Type u} [Field k] {K' : Type w} [Field K'] [Algebra k K'] {N : ℕ}

theorem P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_restrLen_primeOf_eq_finrank_19e1dbc5a26e (y : Fin (N + 1) → K') {j : Fin (N + 1)} (hyj : y j ≠ 0)
    (F : SubSystem k y K') : restrLen (primeOf (S := k) y) F = Module.finrank k F.secs := by sorry

alias «GroundTheory».«Heights₂».«Heights».«Kleiman».«SectionsOverLocalization».«restrLen_primeOf_eq_finrank» := P2M_GroundTheory_Heights__Heights_Kleiman_SectionsOverLocalization_restrLen_primeOf_eq_finrank_19e1dbc5a26e
