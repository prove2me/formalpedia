-- Prove2me | Theorems.hex_7e.hex_a6.Thm_GlobalTheory_CompanionTheory_FinPol_mem_prod_of_mem_tsupport
-- name    : GlobalTheory.CompanionTheory.FinPol.mem_prod_of_mem_tsupport
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T09:39:11.444315+00:00
-- url     : https://prove2.me/theorems/7ea69550-8c5f-5493-baf7-6b0f132c0d5f
-- title:
--   Fin Pol: mem prod of mem tsupport
-- statement:
--   The Fin Pol construction uses the mem prod of mem tsupport property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemProdOfMemTsupport.lean#L38-L46
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicSpectrum/Proofs/BlockDecomposition/MemProdOfMemTsupport.lean#L38-L46

import Mathlib
import Definitions.hex_0a.hex_02.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsUnifAt
import Definitions.hex_5b.hex_de.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalTwistContinuousInvolutionIntegralProperties
import Definitions.hex_60.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteEllipticCharpolyCompactSectionStatement
import Definitions.hex_c7.hex_2a.Def_Development_AutomorphicSpectrum_Proofs_BlockDecomposition_MemProdOfMemTsupport
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod
import Theorems.hex_51.hex_1b.Thm_GlobalTheory_LGrp_LeviDatum_IsOpposite_prod
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField
import Theorems.hex_9f.hex_03.Thm_ReciprocityTheory_ChartRestriction_G_Geo_Tor_Tri_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Matrix Polynomial Filter GlobalTheory.CuspRep GlobalTheory.PRep Formalism.UG Formalism.BasicNotions GlobalTheory.UnitaryBC Formalism.L2.Host GlobalTheory.BCT
open scoped Classical TensorProduct
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField
noncomputable section
open GlobalTheory GlobalTheory.CompanionTheory GlobalTheory.CompanionTheory.FinPol
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem GlobalTheory.CompanionTheory.FinPol.mem_prod_of_mem_tsupport (hU : Unr E) (a b : ℕ) (w : Pl E) {y : GLw a w × GLw b w}
    (hy : y ∈ tsupport ((((GlobalTheory.LFun.KGL w a).prod (GlobalTheory.LFun.KGL w b)) : Set (GLw a w × GLw b w)).indicator
      (1 : GLw a w × GLw b w → ℂ))) :
    y.1 ∈ GlobalTheory.LFun.KGL w a ∧ y.2 ∈ GlobalTheory.LFun.KGL w b := by sorry
