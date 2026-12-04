-- Prove2me | Theorems.hex_d9.hex_4a.Thm_Formalism_L2_Ker_rf_int_swap
-- name    : Formalism.L2.Ker.rf_int_swap
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:59:18.240874+00:00
-- url     : https://prove2.me/theorems/d94a4980-c85f-5187-ad2f-fc7080a03277
-- title:
--   Ker: rf int swap
-- statement:
--   The Ker construction uses the rf int swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L1269-L1271
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L1269-L1271

import Mathlib
import Definitions.hex_e5.hex_91.Def_Formalism_LocalToGlobal_KernelLattices_ThDistC
import Definitions.hex_97.hex_70.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_AlternatingFormStandardHermitian
import Definitions.hex_b2.hex_c7.Def_Formalism_LocalToGlobal_Divisibility_DivisibilityProofs_TuplesP
import Definitions.hex_d2.hex_0e.Def_Formalism_LocalToGlobal_GroupLattices_LevelGatherings_ComplSmulMapE
import Definitions.hex_d6.hex_4f.Def_Formalism_LocalToGlobal_GlobalTheory_GL1_CompactFixesLattice_AdeleIntA
import Definitions.hex_76.hex_d3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_ThDistC
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MvPolynomial
noncomputable section
open Formalism Formalism.L2 Formalism.L2.Ker
open Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Th1.H Formalism.L2.PairingIndexBounds.Mv
variable {V : Type} [AddCommGroup V] [Module ℂ V]

theorem Formalism.L2.Ker.rf_int_swap (H : Sesq V) (hH : IsHerm H) {x y : V} (h : ∃ m : ℤ, altE H x y = (m : ℝ)) : ∃ m : ℤ, altE H y x = (m : ℝ) := by sorry
