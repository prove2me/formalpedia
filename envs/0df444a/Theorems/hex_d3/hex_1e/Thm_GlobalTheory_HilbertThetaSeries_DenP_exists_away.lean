-- Prove2me | Theorems.hex_d3.hex_1e.Thm_GlobalTheory_HilbertThetaSeries_DenP_exists_away
-- name    : GlobalTheory.HilbertThetaSeries.DenP.exists_away
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T14:00:50.842891+00:00
-- url     : https://prove2.me/theorems/d31e1045-9e28-5b3d-a65e-d9d6e8688158
-- title:
--   Den P: exists away
-- statement:
--   The Den P construction uses the exists away property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/IsDelNeZeroCoprimeDenominatorsDifferentGenerator.lean#L51-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/IsDelNeZeroCoprimeDenominatorsDifferentGenerator.lean#L51-L56

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_31.hex_87.Def_Development_AbelianVarietyTheory_Proofs_AdelicLatticeProofs_ExistsUniqueIdeleOfLinearEquivQuotientLocal
import Definitions.hex_5c.hex_3b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_IsDelNeZeroCoprimeDenominatorsDifferentGenerator
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1
import Theorems.hex_8c.hex_32.Thm_GlobalTheory_AdelicU_IsRestrictedProd_exists_away
import Theorems.hex_67.hex_f4.Thm_GlobalTheory_AdelicU_exists_away
import Theorems.hex_84.hex_07.Thm_GlobalTheory_DPLoc_exists_away
import Theorems.hex_f0.hex_8a.Thm_GlobalTheory_SegreCoord_exists_away
import Theorems.hex_79.hex_a3.Thm_GlobalTheory_Specialise_Specializes_exists_away

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix nonZeroDivisors
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.DenP
variable {F : Type} [Field F] [NumberField F]

theorem GlobalTheory.HilbertThetaSeries.DenP.exists_away {p : ℕ} (hp : p.Prime) (x : F) : ∃ N : ℕ, 0 < N ∧ N.Coprime p ∧
    ∀ w : HeightOneSpectrum (𝓞 F), ((p : ℕ) : 𝓞 F) ∉ w.asIdeal → w.valuation F ((N : F) * x) ≤ 1 := by sorry
