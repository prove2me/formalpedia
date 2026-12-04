-- Prove2me | Theorems.hex_8e.hex_14.Thm_Formalism_L2_Ker_eval_jetLin
-- name    : Formalism.L2.Ker.eval_jetLin
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:45:55.008549+00:00
-- url     : https://prove2.me/theorems/8e14b201-2a2e-5e74-8241-0d35396717c4
-- title:
--   Ker: eval jet Lin
-- statement:
--   The Ker construction uses the eval jet Lin property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L688-L698
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L688-L698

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
variable {ι : Type} [Fintype ι] {a b : ℕ}

theorem Formalism.L2.Ker.eval_jetLin (cD : ι → ℂ) (y' : ι × Fin b × Fin b → ℂ) (G : VCx ι a b → ℂ)
    (R : MvPolynomial ((ι × Fin b × Fin b) ⊕ DVar ι a b) ℂ) :
    eval y' (jetLin (jetC cD G) R) = atZero G (evY cD y' R) := by sorry
