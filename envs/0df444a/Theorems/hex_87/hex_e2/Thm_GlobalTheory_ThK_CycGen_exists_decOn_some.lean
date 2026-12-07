-- Prove2me | Theorems.hex_87.hex_e2.Thm_GlobalTheory_ThK_CycGen_exists_decOn_some
-- name    : GlobalTheory.ThK.CycGen.exists_decOn_some
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T01:17:31.639204+00:00
-- url     : https://prove2.me/theorems/87e23c37-e65f-5d42-b92a-9050ec4652b3
-- title:
--   Cyc Gen: exists dec On some
-- statement:
--   The Cyc Gen construction uses the exists dec On some property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialDataDecomposesAtFinitePlaces.lean#L26-L56
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/PolynomialDataDecomposesAtFinitePlaces.lean#L26-L56

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_7e.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ImgSet
import Definitions.hex_15.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PolynomialDataDecomposesAtFinitePlaces
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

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
noncomputable section
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.CycGen
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem GlobalTheory.ThK.CycGen.exists_decOn_some {B : Base F E} {n d : ℕ} {X : Spc F E n} {W : Spc F E d} (M : Model σ X W)
    (Φ : (Fin n × Fin d → AF F) → ℂ) (hΦ : Φ ∈ PolData B M) :
    ∃ (T₀ : Finset (Pl F)) (m : ℕ) (f : Fin m → SInf F (Fin n × Fin d))
      (φ : Fin m → ∀ v : Pl F, (Fin n × Fin d → Fv F v) → ℂ), DecOn B M T₀ Φ m f φ := by sorry
