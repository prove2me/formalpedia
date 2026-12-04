-- Prove2me | Theorems.hex_5d.hex_2b.Thm_Formalism_L2_Ker_rf_loc_div
-- name    : Formalism.L2.Ker.rf_loc_div
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-03T19:59:48.372423+00:00
-- url     : https://prove2.me/theorems/5d2b135d-148a-5cee-abfc-a3f52c99bbef
-- title:
--   Ker: rf loc div
-- statement:
--   The Ker construction uses the rf loc div property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L1498-L1512
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/KernelLattices/KernelLocalFactors/ThDistC.lean#L1498-L1512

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

theorem Formalism.L2.Ker.rf_loc_div (M : Submodule (𝓞 E) W) (Q : HeightOneSpectrum (𝓞 E)) {K : ℕ} (hK : 0 < K) {ε t : 𝓞 E} (ht : t ∉ Q.asIdeal)
    (hd : (K : 𝓞 E) ∣ t * ε) {w : W} (hw : w ∈ localization₂ Q.asIdeal M) : (K : E)⁻¹ • (ε • w) ∈ localization₂ Q.asIdeal M := by sorry
