-- Prove2me | Theorems.hex_ae.hex_a1.Thm_Formalism_L2_Ker_jets_rational_of_degree_form
-- name    : Formalism.L2.Ker.jets_rational_of_degree_form
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-03T19:58:22.326389+00:00
-- url     : https://prove2.me/theorems/aea1887e-4f6e-5bf6-b7a6-c42c6052f04a
-- title:
--   Ker: jets rational of degree form
-- statement:
--   The Ker construction uses the jets rational of degree form property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/JetsRationalOfKernelRationality.lean#L32-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/JetsRationalOfKernelRationality.lean#L32-L32

import Mathlib
import Definitions.hex_94.hex_8f.Def_Formalism_LocalToGlobal_KernelLattices_JetFieldLeKR
import Definitions.hex_8a.hex_d5.Def_Formalism_LocalToGlobal_GlobalTheory_GL3_CubicFields_ComplexMultiplication_ExtEmbEquivComp
import Definitions.hex_d5.hex_7f.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_PeriodLatticeFinitelyGenerated
import Definitions.hex_d9.hex_02.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_JetsRationalOfKernelRationality
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.MainNotions

theorem Formalism.L2.Ker.jets_rational_of_degree_form : JetsRatDegOf := by sorry
