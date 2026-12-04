-- Prove2me | Theorems.hex_53.hex_88.Thm_Formalism_MainNotions_Inhab_lenLoc_of_subsingleton
-- name    : Formalism.MainNotions.Inhab.lenLoc_of_subsingleton
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T09:11:43.49717+00:00
-- url     : https://prove2.me/theorems/5388102f-a4cb-520a-81dc-fbf10677a28f
-- title:
--   Inhab: len Loc of subsingleton
-- statement:
--   The Inhab construction uses the len Loc of subsingleton property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraZero.lean#L25-L33
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/InertJacobiLevels/ExtraZero.lean#L25-L33

import Definitions.hex_63.hex_e7.Def_Formalism_LocalRingCardinality_PrincipalHermitianLattice
import Definitions.hex_80.hex_09.Def_Formalism_LocalRingCardinality_DataDIVDefs
import Definitions.hex_f2.hex_00.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleClassGroupCardPos
import Definitions.hex_1e.hex_40.Def_Formalism_SharpRestriction_InertJacobiLevels_ExtraZero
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
open Formalism.BasicNotions Formalism.BasicNotions.Examples₂ NumberField IsDedekindDomain

theorem Formalism.MainNotions.Inhab.lenLoc_of_subsingleton {K : Type} [Field K] [NumberField K] {V : Type} [AddCommGroup V] [Module (𝓞 K) V]
    [Subsingleton V] (w : HeightOneSpectrum (𝓞 K)) (A B : Submodule (𝓞 K) V) : DV.lenLoc w A B = 0 := by sorry
