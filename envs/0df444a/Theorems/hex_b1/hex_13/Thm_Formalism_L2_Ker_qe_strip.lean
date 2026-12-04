-- Prove2me | Theorems.hex_b1.hex_13.Thm_Formalism_L2_Ker_qe_strip
-- name    : Formalism.L2.Ker.qe_strip
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T10:48:58.839004+00:00
-- url     : https://prove2.me/theorems/b1130b0f-4dc1-5ee1-9f3c-2dea0c40a9a5
-- title:
--   Ker: qe strip
-- statement:
--   The Ker construction uses the qe strip property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L2000-L2024
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L2000-L2024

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
open Formalism.UG Formalism.UG.P
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem Formalism.L2.Ker.qe_strip (P : HeightOneSpectrum (𝓞 E)) (K : Ideal (RInt F E))
    (hK : ∀ P' : HeightOneSpectrum (𝓞 E), P' ≠ P → P'.asIdeal.map (toRInt F E) ⊔ K = ⊤) (I : Ideal (𝓞 E)) :
    I ≠ 0 → ∀ m : ℕ, (P.asIdeal ^ m * I).map (toRInt F E) ≤ K → ∃ n : ℕ, (P.asIdeal ^ n).map (toRInt F E) ≤ K := by sorry
