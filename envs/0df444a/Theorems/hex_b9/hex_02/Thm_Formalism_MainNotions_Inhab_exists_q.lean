-- Prove2me | Theorems.hex_b9.hex_02.Thm_Formalism_MainNotions_Inhab_exists_q
-- name    : Formalism.MainNotions.Inhab.exists_q
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T06:59:57.136971+00:00
-- url     : https://prove2.me/theorems/b902dab9-a653-5361-9cb5-c83aa76a957e
-- title:
--   Inhab: exists q
-- statement:
--   The Inhab construction uses the exists q property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/HostFam.lean#L79-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/HostFam.lean#L79-L103

import Definitions.hex_ea.hex_43.Def_Formalism_LocalRingCardinality_DataHost
import Definitions.hex_50.hex_24.Def_Formalism_FrobeniusOrbits_HostCorollaries
import Definitions.hex_93.hex_66.Def_Formalism_TameInertiaTowers_TowerFieldFoundations
import Definitions.hex_30.hex_e9.Def_Formalism_CyclotomicNorms_StatementI
import Definitions.hex_be.hex_3c.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_NonemptyFieldAxiomsCyclicPow
import Definitions.hex_78.hex_6c.Def_Formalism_SharpRestriction_InertJacobiLevels_HostFam
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.Inhab
open Formalism.BasicNotions Formalism.FrobeniusOrbits Formalism.TwoAdicCyclotomicDecomposition NumberField
open scoped Pointwise

theorem Formalism.MainNotions.Inhab.exists_q (d N : ℕ) (hd : d % 16 = 7) : ∃ q : ℕ, N < q ∧ q.Prime ∧ q % 8 = 3 ∧
    jacobiSym (-(d : ℤ)) q = 1 := by sorry
