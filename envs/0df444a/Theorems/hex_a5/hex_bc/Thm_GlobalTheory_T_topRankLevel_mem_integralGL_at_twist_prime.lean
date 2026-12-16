-- Prove2me | Theorems.hex_a5.hex_bc.Thm_GlobalTheory_T_topRankLevel_mem_integralGL_at_twist_prime
-- name    : GlobalTheory.T.topRankLevel_mem_integralGL_at_twist_prime
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-16T15:44:34.338413+00:00
-- url     : https://prove2.me/theorems/a5bc5192-2ce5-519d-a5cb-a97492817166
-- title:
--   T: top Rank Level mem integral GL at twist prime
-- statement:
--   The T construction uses the top Rank Level mem integral GL at twist prime property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TopRankLevelMemIntegralGLAtTwistPrimeStatement.lean#L11-L15
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/TopRankLevelMemIntegralGLAtTwistPrimeStatement.lean#L11-L15

import Mathlib
import Definitions.hex_da.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TopRankLevelMemIntegralGLAtTwistPrime
import Mathlib
import Definitions.hex_68.hex_2b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_XiTopEqProd
import Definitions.hex_ae.hex_09.Def_Formalism_LocalToGlobal_Columns_XtPhiTopGCongr
import Definitions.hex_f5.hex_f3.Def_Formalism_LocalToGlobal_KernelLattices_KernelLocalFactors_TopLawQ
import Definitions.hex_33.hex_18.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_TopRankLevelMemIntegralGLAtTwistPrimeStatement
import Theorems.hex_55.hex_bd.Thm_UpperTheory_MUQ_mu

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.L2.DIV Formalism.L2.Col Formalism.MainNotions Formalism.L2.Ker GlobalTheory.TwU GlobalTheory.TwV GlobalTheory.TwTop
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.topRankLevel_mem_integralGL_at_twist_prime : ∀ {X : Fields} {Pr : Primes X} {R : Ranks} (Ch : Chars X Pr R.m)
  (sel : HeightOneSpectrum (𝓞 X.F) → HeightOneSpectrum (𝓞 X.E)) {S : Set ℕ} (mu : Tup X.F X.E X.K S)
  (cst : LocCst X (rowSG Pr sel mu)) (j : ℕ) (P : rowSG Pr sel mu), P.1 ∉ Pr.vGs →
  ∀ (g : Sp X.E (R.N j) ≃ₗ[X.E] Sp X.E (R.N j)) (z : X.K), TopLev Ch sel mu cst j P g z → g ∈ GLint X.E (R.N j) P.1 := by sorry
