-- Prove2me | Theorems.hex_79.hex_70.Thm_Formalism_RepresentationBoundsCohomology_JN_invariants_short_exact
-- name    : Formalism.RepresentationBoundsCohomology.JN.invariants_short_exact
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T13:10:26.439932+00:00
-- url     : https://prove2.me/theorems/7970b0ec-bfa1-4d3e-bb08-9f3d26722c88
-- title:
--   JN: invariants short exact
-- statement:
--   The JN construction uses the invariants short exact property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HerrComplexInjectivity/HerrComplexProofs/InvariantsShortExact.lean#L58-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/WachLatticeTwists/HerrComplexInjectivity/HerrComplexProofs/InvariantsShortExact.lean#L58-L93

import Definitions.hex_e2.hex_20.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_GammaSubOneInvariants
import Definitions.hex_44.hex_bf.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_CompositionCaseA
import Definitions.hex_ed.hex_6a.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_WachInvariantsHolds
import Definitions.hex_2f.hex_52.Def_Formalism_WachLatticeTwists_HerrComplexInjectivity_HerrComplexProofs_InvariantsShortExact
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.RepresentationBoundsCohomology Formalism.RepresentationBoundsCohomology.JN
open Formalism.CoboundaryTransfers Formalism.RepresentationBoundsCohomology.N1 Formalism.RepresentationBoundsCohomology.N2

theorem Formalism.RepresentationBoundsCohomology.JN.invariants_short_exact : StatInvSES := by sorry
