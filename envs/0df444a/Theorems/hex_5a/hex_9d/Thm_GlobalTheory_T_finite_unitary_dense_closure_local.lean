-- Prove2me | Theorems.hex_5a.hex_9d.Thm_GlobalTheory_T_finite_unitary_dense_closure_local
-- name    : GlobalTheory.T.finite_unitary_dense_closure_local
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T21:55:33.491583+00:00
-- url     : https://prove2.me/theorems/5a9d3a4f-2e03-52df-8093-ca1a798aab19
-- title:
--   T: finite unitary dense closure local
-- statement:
--   The T construction uses the finite unitary dense closure local property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteUnitaryDenseClosureLocalStatement.lean#L10-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FiniteUnitaryDenseClosureLocalStatement.lean#L10-L11

import Mathlib
import Definitions.hex_b0.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnitaryDenseClosureLocal
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_12.hex_7f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ToGAdMat
import Definitions.hex_5d.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFundamentalDomainMulRight
import Definitions.hex_2c.hex_ba.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FiniteUnitaryDenseClosureLocalStatement
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK GlobalTheory.SiegelSet GlobalTheory.UAut GlobalTheory.ThK.SquareIntegrability GlobalTheory.ThetaCplV
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.finite_unitary_dense_closure_local : ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] (σ : E →ₐ[F] E) (d : ℕ) (W : Spc F E d), IsCMExt F E σ → ∀ h ∈ finU σ W.J, ∀ U : Subgroup (UA σ W.J), IsOpen (U : Set (UA σ W.J)) → ∃ h' ∈ Subgroup.closure (⋃ v : Pl F, UAt σ W (evFin F v)), h'⁻¹ * h ∈ U ∧ h'⁻¹ * h ∈ finU σ W.J := by sorry
