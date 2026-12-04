-- Prove2me | Theorems.hex_67.hex_48.Thm_Formalism_L2_Ker_twisted_decomposition_sum
-- name    : Formalism.L2.Ker.twisted_decomposition_sum
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T19:59:35.137251+00:00
-- url     : https://prove2.me/theorems/6748c03e-5334-529a-b95d-d43ebf36db2f
-- title:
--   Ker: twisted decomposition sum
-- statement:
--   The Ker construction uses the twisted decomposition sum property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L1546-L1574
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L1546-L1574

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
variable {E : Type} [Field E] [NumberField E] [StarRing E]
variable {W : Type} [AddCommGroup W] [Module E W] [Module (𝓞 E) W] [IsScalarTower (𝓞 E) E W]

theorem Formalism.L2.Ker.twisted_decomposition_sum (SS : Finset (HeightOneSpectrum (𝓞 E))) (hSS : ∀ P ∈ SS, conjPrime₂ P ∉ SS) (M : Submodule (𝓞 E) W) {c D : ℕ} (hc : 0 < c) (hD : 0 < D)
    (hcD : c ∣ D) {y : W} (hy : y ∈ twist₂ M c (expS SS)) :
    ∃ a b : W, a ∈ twist₂ M D (fun Q => -expS SS Q) ∧ a ∈ twist₂ M c (expS SS) ∧ b ∈ twist₂ M D (expS SS) ∧ b ∈ twist₂ M c (expS SS) ∧ a + b = y := by sorry
