-- Prove2me | Theorems.hex_b4.hex_b9.Thm_GlobalTheory_T_split_place_vacuum_eigenvalue
-- name    : GlobalTheory.T.split_place_vacuum_eigenvalue
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T22:35:52.177855+00:00
-- url     : https://prove2.me/theorems/b4b931a5-0eec-5fad-8e91-688a3ebe7a59
-- title:
--   T: split place vacuum eigenvalue
-- statement:
--   The T construction uses the split place vacuum eigenvalue property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPlaceVacuumEigenvalueStatement.lean#L17-L21
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SplitPlaceVacuumEigenvalueStatement.lean#L17-L21

import Mathlib
import Definitions.hex_42.hex_ca.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceVacuumEigenvalue
import Mathlib
import Definitions.hex_52.hex_3c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SiegelWeilAnisotropicHermitian
import Definitions.hex_03.hex_e3.Def_Development_AbelianVarietyTheory_Definitions_Divisors_CTSmallCone
import Definitions.hex_cd.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaActionExists
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_91.hex_c9.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsCompactIsOpenUnitsAt
import Definitions.hex_1b.hex_1c.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LatAtVAtStable
import Definitions.hex_e7.hex_65.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EventuallyTwoNotMem
import Definitions.hex_e3.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SplitPlaceVacuumEigenvalueStatement
import Theorems.hex_e2.hex_f1.Thm_GlobalTheory_OddRank_vac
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
set_option maxHeartbeats 1000000

theorem GlobalTheory.T.split_place_vacuum_eigenvalue : GlobalTheory.ThK.KP → ∀ (F E : Type) [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
    (σ : E →ₐ[F] E) (B : Base F E) (n d : ℕ) (X : Spc F E n) (W : Spc F E d) (M : Model σ X W) (χX χW : Chr F E)
    (om : GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels.Rep σ X W) (r s r' s' : ℕ), IsPair B M χX χW om r s r' s' → ∀ v (t : E →ₐ[F] Fv F v), GlobalTheory.PairVac.GoodPlace B M χX v →
      ∀ g ∈ GlobalTheory.InertSph.KAt σ W v, ∀ c : ℂ, Acts (evFin F v) (om (1, g)) (M.vac v) (c • M.vac v) → c = 1 := by sorry
