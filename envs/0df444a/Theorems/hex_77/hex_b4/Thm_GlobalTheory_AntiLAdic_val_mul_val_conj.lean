-- Prove2me | Theorems.hex_77.hex_b4.Thm_GlobalTheory_AntiLAdic_val_mul_val_conj
-- name    : GlobalTheory.AntiLAdic.val_mul_val_conj
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:22:28.399438+00:00
-- url     : https://prove2.me/theorems/77b43eea-860b-546b-b399-4337839eeeaf
-- title:
--   Anti LAdic: val mul val conj
-- statement:
--   The Anti LAdic construction uses the val mul val conj property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPlaceOverMoveValConjPl.lean#L142-L181
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsPlaceOverMoveValConjPl.lean#L142-L181

import Mathlib
import Definitions.hex_59.hex_5d.Def_Formalism_SharpRestriction_LevelLetterCocycles_DataN
import Definitions.hex_fd.hex_0e.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__ExistsUniqueHcharOfFiniteOrder_ea3c3b0616a9bf04
import Definitions.hex_e6.hex_48.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_DenseRangeUnits
import Definitions.hex_cc.hex_e5.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_HeckeCharacterUnramifiedAeAndExistsLevel
import Definitions.hex_0b.hex_92.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_LocalIdeleSndSelf
import Definitions.hex_c1.hex_3a.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_UnderEqIffConjPl
import Definitions.hex_af.hex_af.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_CcSymmAlgebraMapHost
import Definitions.hex_30.hex_04.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsPlaceOverMoveValConjPl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Neutral.B1 ReciprocityTheory.Neutral.Bridge.HCFR Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.L2.Host Formalism.BasicNotions Formalism.FrobeniusOrbits GlobalTheory.HeckeGal
open GlobalTheory.AntiRamConj GlobalTheory.Mem.Chr
open scoped Pointwise
open GlobalTheory GlobalTheory.AntiLAdic
variable {E : Type} [Field E] [NumberField E]
open NumberField IsDedekindDomain
open scoped Pointwise
variable {E : Type} [Field E] [NumberField E]

theorem GlobalTheory.AntiLAdic.val_mul_val_conj {F : Type} [Field F] [NumberField F] [Algebra F E] (c : E ≃ₐ[F] E)
    (h2 : Module.finrank F E = 2) (hne : c ≠ 1)
    (hr : ∀ (P : HeightOneSpectrum (𝓞 E)) (k : Fˣ), _root_.Formalism.L2.Host.ordF P (_root_.Formalism.L2.Host.upF F k) = _root_.Formalism.L2.Host.ordF (P.under (𝓞 F)) k)
    (χ : _root_.Formalism.L2.Host.HChar E) (ht : χ.TrivOn F) {v v' : HeightOneSpectrum (𝓞 E)} (h : _root_.GlobalTheory.Mem.Chr.ConjPl c.toRingEquiv v v')
    (hu : χ.UnrAt v) (hu' : χ.UnrAt v') : χ.val v * χ.val v' = 1 := by sorry
