-- Prove2me | Theorems.hex_5d.hex_ca.Thm_UpperTheory_hasFixed_of_algNorm_fixed_ne_bot
-- name    : UpperTheory.hasFixed_of_algNorm_fixed_ne_bot
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-04T20:15:23.047577+00:00
-- url     : https://prove2.me/theorems/5dca029a-f32f-51e9-91a4-587976a3ab01
-- title:
--   Upper Theory: has Fixed of alg Norm fixed ne bot
-- statement:
--   The Upper Theory construction uses the has Fixed of alg Norm fixed ne bot property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/HasFixedOfAlgNormFixedNeBot.lean#L29-L37
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/BuildingsResidueChars/HasFixedOfAlgNormFixedNeBot.lean#L29-L37

import Definitions.hex_9b.hex_d7.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_LocIsotypic
import Definitions.hex_9b.hex_10.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ConclusionAbsPow_62651d105448ad37
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_b1.hex_2b.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_BuildingsResidueChars_HasFixedOfAlgNormFixedNeBot
import Theorems.hex_d2.hex_79.Thm_Formalism_MainNotions_WeightAlgebra_ClosedFixedPowerForm_fixed
import Theorems.hex_10.hex_30.Thm_Formalism_MainNotions_WeightAlgebra_ClosedSupNormFirstForm_fixed
import Theorems.hex_2e.hex_8c.Thm_Formalism_MainNotions_WeightFamilies_ClosedAbsoluteShare_fixed
import Theorems.hex_eb.hex_10.Thm_GlobalTheory_LocalData_isLocalField

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Neutral.B1 Formalism.L2.Host Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N ValuativeRel
open GlobalTheory.WeilDeligne GlobalTheory.LocLanglands GlobalTheory.LocGL GlobalTheory.GalOfCusp
attribute [local instance] GlobalTheory.LocalData.complRel GlobalTheory.LocalData.isLocalField

theorem UpperTheory.hasFixed_of_algNorm_fixed_ne_bot :
    ∀ (F : Type) [Field F] [NumberField F] (w : HeightOneSpectrum (𝓞 F)) (n : ℕ) (σ : GlobalTheory.CuspRep.SmIrr (GL (Fin n) (w.adicCompletion F)))
    (U : Subgroup (GL (Fin n) (w.adicCompletion F))), U ≤ GlobalTheory.SplitWeil.KO (w.adicCompletion F) (Fin n) →
    GlobalTheory.PRep.fixed (algNorm σ).rep U ≠ ⊥ → UpperTheory.V.Af.HasFixed σ.ρ U := by sorry
