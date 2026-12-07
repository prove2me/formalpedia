-- Prove2me | Theorems.hex_58.hex_74.Thm_GlobalTheory_T_jacquet_subquotient_char_exists
-- name    : GlobalTheory.T.jacquet_subquotient_char_exists
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T18:14:52.598484+00:00
-- url     : https://prove2.me/theorems/58742efd-bb74-5811-823b-d600e133c2fb
-- title:
--   T: jacquet subquotient char exists
-- statement:
--   The T construction uses the jacquet subquotient char exists property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetSubquotientCharExistsStatement.lean#L9-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/JacquetSubquotientCharExistsStatement.lean#L9-L18

import Mathlib
import Definitions.hex_a0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetSubquotientCharExists
import Mathlib
import Definitions.hex_1e.hex_d9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsMidJacAt
import Definitions.hex_8f.hex_f0.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsDetProdConstAt
import Definitions.hex_7e.hex_4a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_WittRankLeSignatureSum
import Definitions.hex_38.hex_78.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_JacquetSubquotientCharExistsStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.AdelicU GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThK.DetProd
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.jacquet_subquotient_char_exists : ∀ (k : Type) [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k],
    GlobalTheory.Published.GeometricLemmaFiltration →
    ∀ (a a' l n : ℕ) (h : l + n ≤ a + a') (α β : kˣ →* ℂˣ), GlobalTheory.SplitWeil.IsUnram α → GlobalTheory.SplitWeil.IsUnram β →
    ∀ ρ : GlobalTheory.CuspRep.SmIrr (GL (Fin n) k),
      GlobalTheory.SmGL.IsSubquotient ρ.ρ (GlobalTheory.ThK.MidJac.midJac l n (a + a') h (GlobalTheory.ThK.MidJac.detInd a a' α β)) →
      ∃ x x' j j' : ℕ, x + x' = n ∧ j + j' = l ∧ j + x ≤ a ∧ j' + x' ≤ a' ∧
        GlobalTheory.ThK.DetProd.IsDetProdConst x x'
          (α * GlobalTheory.SmGL.absPow k ((((1 : ℝ) - a) / 2 + j + ((x : ℝ) - 1) / 2 : ℝ) : ℂ))
          (β * GlobalTheory.SmGL.absPow k ((((1 : ℝ) - a') / 2 + j' + ((x' : ℝ) - 1) / 2 : ℝ) : ℂ)) ρ.ρ := by sorry
