-- Prove2me | Theorems.hex_94.hex_a3.Thm_GlobalTheory_EisCT_exists_unipRad_stabL_big
-- name    : GlobalTheory.EisCT.exists_unipRad_stabL_big
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:32:01.823272+00:00
-- url     : https://prove2.me/theorems/94a36ffa-bebd-5418-a8cc-00ffb605e692
-- title:
--   Eis CT: exists unip Rad stab L big
-- statement:
--   The Eis CT construction uses the exists unip Rad stab L big property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BruhatCellRationalDecomposition.lean#L110-L187
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/BruhatCellRationalDecomposition.lean#L110-L187

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_4b.hex_bc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_BruhatCellRationalDecomposition
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open scoped TensorProduct NNReal Matrix
open NumberField MeasureTheory Filter Topology Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.EisRes
open GlobalTheory.Doubling (absE)
open Formalism.UG (cT)
open GlobalTheory.EisCT.Eichler

theorem GlobalTheory.EisCT.exists_unipRad_stabL_big : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (n : ℕ)
    (J : Matrix (Fin n) (Fin n) E) (r : ℕ) (X Y : Matrix (Fin n) (Fin (r + 1)) E),
    IsCMExt F E σ → IsHermND σ J → IsWittFrame σ J X Y →
    ∀ w ∈ ratPts σ J, (matHom _ σ J w).1 * adMat F (col0 Y) = adMat F (col0 X) →
    ∀ γ ∈ ratPts σ J, ¬ GlobalTheory.EisCT.OrthL σ J (col0 X) γ →
    ∃ ν : (ratPts σ J).subgroupOf (unipRad σ J (col0 X)), GlobalTheory.EisCT.StabL σ J (col0 X) (w * ν.1.1 * γ⁻¹) := by sorry
