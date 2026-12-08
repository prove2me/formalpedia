-- Prove2me | Theorems.hex_83.hex_77.Thm_GlobalTheory_T_exists_fundamentalDomain_rationalBlockUnipotentGL
-- name    : GlobalTheory.T.exists_fundamentalDomain_rationalBlockUnipotentGL
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-08T02:46:59.106551+00:00
-- url     : https://prove2.me/theorems/8377ef4d-76d9-5b61-86b1-9096d6c3112c
-- title:
--   T: exists fundamental Domain rational Block Unipotent GL
-- statement:
--   The T construction uses the exists fundamental Domain rational Block Unipotent GL property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFundamentalDomainRationalBlockUnipotentGLStatement.lean#L7-L8
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFundamentalDomainRationalBlockUnipotentGLStatement.lean#L7-L8

import Mathlib
import Definitions.hex_7f.hex_25.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainRationalBlockUnipotentGL
import Definitions.hex_29.hex_37.Def_P2M_Def_Development_AbelianVarietyTheory_PublishedTheorems_AutomorphicForms__CuspRapidDecaySiegelGL_ef5aadc944433f57
import Definitions.hex_b0.hex_9c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SelfMemSpanK
import Definitions.hex_17.hex_70.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFundamentalDomainRationalBlockUnipotentGLStatement
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.CuspRep GlobalTheory.CuspQuot GlobalTheory.AutGrowth MeasureTheory GroundTheory.Global GroundTheory.Automorphic GroundTheory.Automorphic.Reduction
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.exists_fundamentalDomain_rationalBlockUnipotentGL : ∀ (E : Type) [Field E] [NumberField E] [IsTotallyComplex E] (a : ℕ) (s : ℕ) [MeasurableSpace (BlockIx a s → Ad E)] [BorelSpace (BlockIx a s → Ad E)] (μ : Measure (BlockIx a s → Ad E)) [μ.IsAddHaarMeasure], ∃ 𝓕 : Set (BlockIx a s → Ad E), IsAddFundamentalDomain (ratN E a s) 𝓕 μ ∧ μ 𝓕 ≠ 0 ∧ μ 𝓕 < ⊤ := by sorry
