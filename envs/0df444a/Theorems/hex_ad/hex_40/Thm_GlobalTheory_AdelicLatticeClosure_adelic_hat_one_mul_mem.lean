-- Prove2me | Theorems.hex_ad.hex_40.Thm_GlobalTheory_AdelicLatticeClosure_adelic_hat_one_mul_mem
-- name    : GlobalTheory.AdelicLatticeClosure.adelic_hat_one_mul_mem
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T00:00:05.659826+00:00
-- url     : https://prove2.me/theorems/ad401e0f-10de-53d0-84f0-c24a01bf1a97
-- title:
--   Adelic Lattice Closure: adelic hat one mul mem
-- statement:
--   The Adelic Lattice Closure construction uses the adelic hat one mul mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdelicHatMulOfMulClosed.lean#L35-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/AdelicHatMulOfMulClosed.lean#L35-L47

import Mathlib
import Definitions.hex_65.hex_83.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_ExistsSingle
import Definitions.hex_3b.hex_32.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_FlagLevelCharacterEqPsiDivN
import Definitions.hex_4c.hex_d1.Def_Formalism_LocalToGlobal_SiegelLatticeTheory_HaarTransversals_PoincareInHH
import Definitions.hex_cf.hex_e1.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ParahoricLevelLiftsExist
import Definitions.hex_d3.hex_81.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_AdelicHatMulOfMulClosed
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.AdelicLatticeClosure
open NumberField IsDedekindDomain
open scoped TensorProduct

theorem GlobalTheory.AdelicLatticeClosure.adelic_hat_one_mul_mem {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E]
    [Algebra F E] {z w : GlobalTheory.AdLat.RA F E}
    (hz : z ∈ GlobalTheory.AdLat.hat1 F
      (↑(1 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) : Set E))
    (hw : w ∈ GlobalTheory.AdLat.hat1 F
      (↑(1 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) : Set E)) :
    z * w ∈ GlobalTheory.AdLat.hat1 F
      (↑(1 : FractionalIdeal (nonZeroDivisors (𝓞 E)) E) : Set E) := by sorry
