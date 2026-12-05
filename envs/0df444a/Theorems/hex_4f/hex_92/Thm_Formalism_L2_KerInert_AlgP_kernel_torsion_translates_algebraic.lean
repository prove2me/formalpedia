-- Prove2me | Theorems.hex_4f.hex_92.Thm_Formalism_L2_KerInert_AlgP_kernel_torsion_translates_algebraic
-- name    : Formalism.L2.KerInert.AlgP.kernel_torsion_translates_algebraic
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T14:41:07.16561+00:00
-- url     : https://prove2.me/theorems/4f9251e7-f106-5bfd-b3c1-9c1a168ba22a
-- title:
--   Alg P: kernel torsion translates algebraic
-- statement:
--   The Alg P construction uses the kernel torsion translates algebraic property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L564-L564
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/InertKernelTheory/InertCoprimeLemmas/AlgKleinPf.lean#L564-L564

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

theorem Formalism.L2.KerInert.AlgP.kernel_torsion_translates_algebraic : KerTransAll := by sorry
