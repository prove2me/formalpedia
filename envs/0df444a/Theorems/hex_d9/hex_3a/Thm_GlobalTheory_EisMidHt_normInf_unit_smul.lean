-- Prove2me | Theorems.hex_d9.hex_3a.Thm_GlobalTheory_EisMidHt_normInf_unit_smul
-- name    : GlobalTheory.EisMidHt.normInf_unit_smul
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:45:26.610203+00:00
-- url     : https://prove2.me/theorems/d93a541b-0a94-5a23-9201-cf5b92aea9cb
-- title:
--   Eis Mid Ht: norm Inf unit smul
-- statement:
--   The Eis Mid Ht construction uses the norm Inf unit smul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightFirstColumnPositive.lean#L59-L65
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HeightFirstColumnPositive.lean#L59-L65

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

theorem GlobalTheory.EisMidHt.normInf_unit_smul : ∀ {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {n : ℕ}
    (a : GL (Fin n) (AF F ⊗[F] E)) (w : InfinitePlace F) (μ : (w.Completion ⊗[F] E)ˣ) (u : Fin n → w.Completion ⊗[F] E),
      normInf a w ((μ : w.Completion ⊗[F] E) • u) = absEw F E w μ * normInf a w u := by sorry
