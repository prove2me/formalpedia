-- Prove2me | Theorems.hex_d7.hex_98.Thm_GlobalTheory_PolChar_exists_compNorm_eq
-- name    : GlobalTheory.PolChar.exists_compNorm_eq
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T08:50:36.837027+00:00
-- url     : https://prove2.me/theorems/d79899b9-70a2-51aa-acf0-1110273e29bd
-- title:
--   Pol Char: exists comp Norm eq
-- statement:
--   The Pol Char construction uses the exists comp Norm eq property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompNormEq.lean#L11-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsCompNormEq.lean#L11-L19

import Mathlib
import Definitions.hex_b0.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ApplyIdeleMapInfIdeleNegOne
import Definitions.hex_05.hex_b3.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_GaloisCohomology__ContinuousAdeleNorm_803c53859f43b0b6
import Definitions.hex_4b.hex_95.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsCompNormEq
import Theorems.hex_5c.hex_9b.Thm_Formalism_DivisionValues_compNorm

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.L2.Host GlobalTheory.UnitaryBC
open GlobalTheory GlobalTheory.PolChar

theorem GlobalTheory.PolChar.exists_compNorm_eq : ∀ {E : Type} [Field E] [NumberField E] [IsCMField E] {χ : Formalism.L2.Host.HChar E} {u : ℝ},
    χ.IsAbsPow u → ∃ ψ : Formalism.L2.Host.HChar (maximalRealSubfield E),
      GlobalTheory.GalOfCusp.compNorm E ψ = χ * (GlobalTheory.ThetaPull.thetaChar χ)⁻¹ ∧
        ∀ v : InfinitePlace (maximalRealSubfield E), ψ.locInf v (-1) = 1 := by sorry
