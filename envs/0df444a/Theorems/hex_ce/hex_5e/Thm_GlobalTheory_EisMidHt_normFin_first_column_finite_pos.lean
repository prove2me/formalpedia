-- Prove2me | Theorems.hex_ce.hex_5e.Thm_GlobalTheory_EisMidHt_normFin_first_column_finite_pos
-- name    : GlobalTheory.EisMidHt.normFin_first_column_finite_pos
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:45:35.581263+00:00
-- url     : https://prove2.me/theorems/ce5e7dd1-4995-5eeb-b555-17f3dedf5e38
-- title:
--   Eis Mid Ht: norm Fin first column finite pos
-- statement:
--   The Eis Mid Ht construction uses the norm Fin first column finite pos property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightFirstColumnPositive.lean#L148-L275
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightFirstColumnPositive.lean#L148-L275

import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_e6.hex_08.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EisAtMinusRho
import Definitions.hex_12.hex_af.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CoreConcl
import Definitions.hex_c9.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsTransv
import Definitions.hex_5c.hex_b3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsLineReps
import Definitions.hex_b9.hex_4c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HeightFirstColumnPositive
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
open IsDedekindDomain
noncomputable section
open GlobalTheory GlobalTheory.EisMidHt
open GlobalTheory.Doubling (absEv absEw unitFin unitInf)

theorem GlobalTheory.EisMidHt.normFin_first_column_finite_pos : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) {n : ℕ} (J : Matrix (Fin n) (Fin n) E) {r : ℕ} (X Y : Matrix (Fin n) (Fin (r + 1)) E)
    (L : Submodule (𝓞 E) (Fin n → E)) (a : GL (Fin n) (AF F ⊗[F] E)),
    IsCMExt F E σ → IsHermND σ J → IsWittFrame σ J X Y → GlobalTheory.EisLine.IsAdapted σ J X Y L a →
      (Function.mulSupport fun v : HeightOneSpectrum (𝓞 F) =>
        normFin F L v (fun i => compFin F E v (adVec F (firstColumn X) i))).Finite ∧
      ∀ v, 0 < normFin F L v (fun i => compFin F E v (adVec F (firstColumn X) i)) := by sorry
