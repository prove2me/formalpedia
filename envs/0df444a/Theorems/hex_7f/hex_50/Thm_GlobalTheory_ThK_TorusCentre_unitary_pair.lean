-- Prove2me | Theorems.hex_7f.hex_50.Thm_GlobalTheory_ThK_TorusCentre_unitary_pair
-- name    : GlobalTheory.ThK.TorusCentre.unitary_pair
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:13:24.38758+00:00
-- url     : https://prove2.me/theorems/7f50bb57-23af-5eb5-9bc0-a8e92a7d8e2a
-- title:
--   Torus Centre: unitary pair
-- statement:
--   The Torus Centre construction uses the unitary pair property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNeZeroOfIsSkew.lean#L259-L263
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/DetNeZeroOfIsSkew.lean#L259-L263

import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_4b.hex_a8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DetNeZeroOfIsSkew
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
open GlobalTheory.Doubling (absE)
open GlobalTheory GlobalTheory.ThK GlobalTheory.ThK.TorusCentre
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}
variable {d : ℕ} {J : Matrix (Fin d) (Fin d) E}

theorem GlobalTheory.ThK.TorusCentre.unitary_pair (g : UA σ J) (a b : Fin d → AE F E) :
    (mat g *ᵥ a) ⬝ᵥ incM F J *ᵥ (fun i => (cA σ).toRingHom ((mat g *ᵥ b) i)) =
      a ⬝ᵥ incM F J *ᵥ (fun i => (cA σ).toRingHom (b i)) := by sorry
