-- Prove2me | Theorems.hex_6b.hex_92.Thm_BookProof_YangMillsFockGapChain_ym_fock_vacuum_annihilated
-- name    : BookProof.YangMillsFockGapChain.ym_fock_vacuum_annihilated
-- status  : Proved
-- author  : @leonardopedro
-- created : 2026-10-16T23:47:10.314973+00:00
-- url     : https://prove2.me/theorems/6b9283fe-f44f-4677-bb36-c7c6a0fe20a3
-- title:
--   `BookProof.YangMillsFockGapChain.ym_fock_vacuum_annihilated` : dGamma (ymFockCol e fabc) vac = 0
-- statement:
--   Prove the following Lean 4 theorem from `ChapterYangMillsFockGapChain`.
--
--   `BookProof.YangMillsFockGapChain.ym_fock_vacuum_annihilated` : dGamma (ymFockCol e fabc) vac = 0
--
--   Formalization note: Lean 4 identifier `BookProof.YangMillsFockGapChain.ym_fock_vacuum_annihilated`.

-- Generated from ChapterYangMillsFockGapChain.lean — theorem BookProof.YangMillsFockGapChain.ym_fock_vacuum_annihilated
import Definitions.hex_a7.hex_a1.Def_ChapterFockNumberPreservingGap
import Definitions.hex_d1.hex_58.Def_ChapterFockInteractionStability
import Definitions.hex_9d.hex_84.Def_ChapterFockFieldPerturbation
import Definitions.hex_25.hex_74.Def_ChapterFarisLavine
import Definitions.hex_f5.hex_26.Def_ChapterHermiteGalerkinFriedrichs
import Definitions.hex_99.hex_ab.Def_ChapterYangMillsHermite
import Definitions.hex_16.hex_f4.Def_ChapterHermiteProductCore
import Definitions.hex_35.hex_4a.Def_ChapterYangMillsFriedrichs
import Definitions.hex_09.hex_60.Def_ChapterBandEnclosure
import Mathlib
import Definitions.hex_97.hex_57.Def_ChapterYangMillsFockGapChain
import Definitions.hex_3e.hex_5c.Def_ChapterFockOneParticleGap
import Definitions.hex_4c.hex_01.Def_ChapterFockSecondQuantization
open BookProof.FockOneParticleGap
open BookProof.FockSecondQuantization
open BookProof.YangMillsFockGapChain


noncomputable section


open BookProof.FockSecondQuantization BookProof.FockOneParticleGap
open BookProof.FockNumberPreservingGap BookProof.FockInteractionStability
open BookProof.FockFieldPerturbation
open BookProof.FarisLavine BookProof.HermiteGalerkin
open BookProof.YangMillsHermite BookProof.HermiteProductCore
open BookProof.YangMillsFriedrichs BookProof.BandEnclosure

variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℂ F]
variable (e : ℕ ≃ (Fin 99 →₀ ℕ)) (fabc : Fin 8 → Fin 8 → Fin 8 → ℝ)

theorem BookProof.YangMillsFockGapChain.ym_fock_vacuum_annihilated : dGamma (ymFockCol e fabc) vac = 0 := by sorry
