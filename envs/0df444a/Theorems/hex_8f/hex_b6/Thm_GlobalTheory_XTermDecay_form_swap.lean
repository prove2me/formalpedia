-- Prove2me | Theorems.hex_8f.hex_b6.Thm_GlobalTheory_XTermDecay_form_swap
-- name    : GlobalTheory.XTermDecay.form_swap
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T10:17:40.316155+00:00
-- url     : https://prove2.me/theorems/8fb6924c-7b31-527b-89be-8541216c6ed9
-- title:
--   XTerm Decay: form swap
-- statement:
--   The XTerm Decay construction uses the form swap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAStabilizerThetaGlobal.lean#L367-L374
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ConfigAStabilizerThetaGlobal.lean#L367-L374

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_b3.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DoublingConfigurationLeviIntegralImports
import Definitions.hex_9b.hex_3f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WeilRepresentationPreservesSchwartz
import Definitions.hex_c3.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EigenIntertwinerGoodModels
import Definitions.hex_93.hex_c7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsHaarOfIsCompact
import Definitions.hex_97.hex_d3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsClosedAdelicLatticeClosureStatement
import Definitions.hex_02.hex_73.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RelativelyCompactStabilizerStatement
import Definitions.hex_5e.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsINeZeroKind
import Definitions.hex_c3.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ContinuousSmulSemi
import Definitions.hex_10.hex_62.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzTranslationSeminormBoundStatement
import Definitions.hex_11.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzCharacterSeminormBoundStatement
import Definitions.hex_54.hex_75.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SchwartzFamilyFiniteDimSpanStatement
import Definitions.hex_79.hex_d7.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergSchwartzFiniteValuesStatement
import Definitions.hex_0f.hex_17.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeisenbergCharacterMinusOneStatement
import Definitions.hex_f2.hex_a0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymplecticTraceBasisExistsStatement
import Definitions.hex_2c.hex_30.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ConfigAStabilizerThetaGlobal
import Theorems.hex_3c.hex_17.Thm_GlobalTheory_SplitUnitary_form_swap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField IsDedekindDomain MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK
open GlobalTheory.Doubling (absE)
open scoped Classical
noncomputable section
open GlobalTheory GlobalTheory.XTermDecay
open GlobalTheory.HeisSchA GlobalTheory.Published.Metaplectic GlobalTheory.DiffDecay
variable {F : Type} [Field F] [NumberField F] {κ : Type} [Fintype κ]
variable {E : Type} [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.XTermDecay.form_swap (hcm : IsCMExt F E σ) {n : ℕ} {J : Matrix (Fin n) (Fin n) E} (hJ : ∀ i j, σ (J j i) = -J i j)
    (x y : Fin n → E) : form σ J y x = -σ (form σ J x y) := by sorry
