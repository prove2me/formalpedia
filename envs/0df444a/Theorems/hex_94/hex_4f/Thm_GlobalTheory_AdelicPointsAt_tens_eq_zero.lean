-- Prove2me | Theorems.hex_94.hex_4f.Thm_GlobalTheory_AdelicPointsAt_tens_eq_zero
-- name    : GlobalTheory.AdelicPointsAt.tens_eq_zero
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-08T00:20:28.512993+00:00
-- url     : https://prove2.me/theorems/944f1a7f-e087-5594-9c01-c8cefcf36f92
-- title:
--   Adelic Points At: tens eq zero
-- statement:
--   The Adelic Points At construction uses the tens eq zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalEmbeddingRangeCharacterization.lean#L29-L55
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/LocalEmbeddingRangeCharacterization.lean#L29-L55

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_8d.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAtAlt
import Definitions.hex_b8.hex_0a.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_IwasawaIsotropicStabilizerInertPlace
import Definitions.hex_1f.hex_ab.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LocalEmbeddingRangeCharacterization
import Theorems.hex_e0.hex_2e.Thm_GlobalTheory_LFun_IsSatVecU_map
import Theorems.hex_23.hex_15.Thm_GlobalTheory_Orb_IsRegSS_map
import Theorems.hex_fc.hex_7d.Thm_GlobalTheory_RestrMeas_IsHaarProd_map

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
open GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.IndLine
noncomputable section
open GlobalTheory GlobalTheory.AdelicPointsAt
open GlobalTheory.IndefiniteRowSideFullHecke.AdelicUnitaryGroups (mapH)
variable {F E : Type} [Field F] [NumberField F] [Field E] [Algebra F E]

theorem GlobalTheory.AdelicPointsAt.tens_eq_zero (x : AF F ⊗[F] E)
    (h1 : Algebra.TensorProduct.map (fstA F) (AlgHom.id F E) x = 0)
    (h2 : ∀ w : HeightOneSpectrum (𝓞 F), Algebra.TensorProduct.map (evFin F w) (AlgHom.id F E) x = 0) :
    x = 0 := by sorry
