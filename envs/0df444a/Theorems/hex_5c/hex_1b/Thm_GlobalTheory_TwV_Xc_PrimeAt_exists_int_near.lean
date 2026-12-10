-- Prove2me | Theorems.hex_5c.hex_1b.Thm_GlobalTheory_TwV_Xc_PrimeAt_exists_int_near
-- name    : GlobalTheory.TwV.Xc.PrimeAt.exists_int_near
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-10T14:57:07.762025+00:00
-- url     : https://prove2.me/theorems/5c1bea70-4ca3-577d-949b-e8c46ea2de29
-- title:
--   Prime At: exists int near
-- statement:
--   The Prime At construction uses the exists int near property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsPrimeUnderFirstFactorAtPlaceOverP.lean#L15-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/SatakeParameters/ExistsPrimeUnderFirstFactorAtPlaceOverP.lean#L15-L47

import Mathlib
import Definitions.hex_31.hex_31.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_SameOffRefl
import Definitions.hex_1e.hex_d3.Def_Formalism_LocalToGlobal_GroupLattices_TiedFamilies_TiePtOne
import Definitions.hex_3e.hex_08.Def_Formalism_SharpRestriction_GrowthBounds_ChartedClasses_ToLEInvApply
import Definitions.hex_31.hex_8d.Def_Development_AbelianVarietyTheory_Definitions_GaloisGeometry_ExistsMidLevIff
import Definitions.hex_85.hex_0b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_ExistsPrimeUnderFirstFactorAtPlaceOverP
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G Formalism.L2.G Formalism.L2.G.Cmp Formalism.L2.Forms Formalism.UG Formalism.L2.DIV Formalism.L2.G.Pend Formalism.L2.PairingIndexBounds.F Formalism.MainNotions.G.KAat GlobalTheory.TwV GlobalTheory.TwV.Xc TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.TwV GlobalTheory.TwV.Xc GlobalTheory.TwV.Xc.PrimeAt
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n p : ℕ} {G : GAtP p}

theorem GlobalTheory.TwV.Xc.PrimeAt.exists_int_near (v : HeightOneSpectrum (𝓞 F)) (a : v.adicCompletion F)
    (ha : a ∈ v.adicCompletionIntegers F) (c : v.adicCompletion F) (hc0 : c ≠ 0) (hc : Valued.v c ≤ 1) :
    ∃ r : 𝓞 F, Valued.v (a - algebraMap F (v.adicCompletion F) (algebraMap (𝓞 F) F r)) ≤ Valued.v c := by sorry
