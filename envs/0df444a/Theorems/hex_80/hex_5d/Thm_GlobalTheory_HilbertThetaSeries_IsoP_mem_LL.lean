-- Prove2me | Theorems.hex_80.hex_5d.Thm_GlobalTheory_HilbertThetaSeries_IsoP_mem_LL
-- name    : GlobalTheory.HilbertThetaSeries.IsoP.mem_LL
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-18T15:03:30.004523+00:00
-- url     : https://prove2.me/theorems/805d9c21-1702-5a58-a620-004bd3801cbe
-- title:
--   Iso P: mem LL
-- statement:
--   The Iso P construction uses the mem LL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/IntMatrixIsometryPrimeOrderLatticeStability.lean#L25-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaussSumFiltrations/IntMatrixIsometryPrimeOrderLatticeStability.lean#L25-L26

import Mathlib
import Definitions.hex_f7.hex_f7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_EvenPos
import Definitions.hex_2d.hex_9e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaussSumFiltrations_IntMatrixIsometryPrimeOrderLatticeStability
import Theorems.hex_ad.hex_6a.Thm_Formalism_FourierDecayAlt_P_A5x5_mem_LL
import Theorems.hex_99.hex_d3.Thm_Formalism_FourierDecayAlt_P_LEx1_L2
import Theorems.hex_45.hex_b3.Thm_Formalism_FourierDecayAlt_P_LEx2_L2
import Theorems.hex_52.hex_8d.Thm_Formalism_FourierDecayAlt_P_NFx4_NO_B1

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual GlobalTheory.CuspRep UpperTheory.V UpperTheory.V.Af UpperTheory.V.Sd GlobalTheory.HilbertThetaSeries
open scoped Matrix
open GlobalTheory GlobalTheory.HilbertThetaSeries GlobalTheory.HilbertThetaSeries.IsoP
variable {F : Type} [Field F] {κ : Type} [Fintype κ] [DecidableEq κ]

theorem GlobalTheory.HilbertThetaSeries.IsoP.mem_LL (x : κ → F) : x ∈ LL F κ ↔ ∀ i, x i ∈ integralClosure ℤ F := by sorry
