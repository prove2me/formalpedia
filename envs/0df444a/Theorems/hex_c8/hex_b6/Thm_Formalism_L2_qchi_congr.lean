-- Prove2me | Theorems.hex_c8.hex_b6.Thm_Formalism_L2_qchi_congr
-- name    : Formalism.L2.qchi_congr
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T04:38:10.118604+00:00
-- url     : https://prove2.me/theorems/c8b6ff6a-0c23-4219-8d19-b6413efe338c
-- title:
--   L2: qchi congr
-- statement:
--   The L2 construction uses the qchi congr property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/TwoPowS0EqTwoPartModulus.lean#L217-L247
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/NormalizedHeckeFactors/TwoPowS0EqTwoPartModulus.lean#L217-L247

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_b9.hex_7f.Def_Formalism_LocalToGlobal_GaloisLevelStructure_TiedHecke
import Definitions.hex_07.hex_f0.Def_Formalism_LocalToGlobal_NormalizedHeckeFactors_TwoPowS0EqTwoPartModulus
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism.BasicNotions NumberField IsDedekindDomain ReciprocityTheory.Gal
open Formalism Formalism.L2
open Polynomial

theorem Formalism.L2.qchi_congr (D : D7) (χ' : ∀ k, D.nd.PlG k → Fin D.R.m → (ZMod (D.host.g k))ˣ)
    (h : ∀ k v j, χ' k v j = D.nd.chiT k v j ∨ χ' k v j = (D.nd.chiT k v j)⁻¹) :
    IntermediateField.adjoin ℚ {z | ∃ (k : Fin 2) (v : D.nd.PlG k) (j : Fin D.R.m),
      haveI : Fact (D.host.g k).Prime := ⟨D.host.g_prime k⟩
      z = D.ntypes.teichC k (algebraMap (ZMod (D.host.g k)) (Formalism.CyclotomicNorms.Fbar (D.host.g k))
        ((χ' k v j : ZMod (D.host.g k))))} = D.ntypes.Qchi := by sorry
