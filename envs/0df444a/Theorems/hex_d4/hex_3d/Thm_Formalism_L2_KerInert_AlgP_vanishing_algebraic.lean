-- Prove2me | Theorems.hex_d4.hex_3d.Thm_Formalism_L2_KerInert_AlgP_vanishing_algebraic
-- name    : Formalism.L2.KerInert.AlgP.vanishing_algebraic
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T14:40:37.778023+00:00
-- url     : https://prove2.me/theorems/d43d7bb8-9776-555a-b0f5-365911e33f38
-- title:
--   Alg P: vanishing algebraic
-- statement:
--   The Alg P construction uses the vanishing algebraic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L570-L570
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L570-L570

import Definitions.hex_e9.hex_79.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKlein
import Definitions.hex_2b.hex_19.Def_Formalism_LocalToGlobal_InertKernelTheory_InertCoprimeLemmas_AlgKleinPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.KerInert
open NumberField Formalism.BasicNotions Classical
open scoped ComplexConjugate Topology
open Formalism.L2.KerInert.AlgP

theorem Formalism.L2.KerInert.AlgP.vanishing_algebraic : Formalism.L2.GlobalTheoryTheory.IntegralLatticeDensity.RestB.ZeroAlg := by sorry
