-- Prove2me | Theorems.hex_cd.hex_53.Thm_GlobalTheory_DblVacUnip_uni_mulVec_mem
-- name    : GlobalTheory.DblVacUnip.uni_mulVec_mem
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-04T18:16:11.587807+00:00
-- url     : https://prove2.me/theorems/cd53d31d-df81-5c86-a9a3-dc248458d3f8
-- title:
--   Dbl Vac Unip: uni mul Vec mem
-- statement:
--   The Dbl Vac Unip construction uses the uni mul Vec mem property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsUnipotentDoubledStabilizerAddsDiagonalBloc.lean#L97-L103
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/TwistedOperators/ExistsUnipotentDoubledStabilizerAddsDiagonalBloc.lean#L97-L103

import Mathlib
import Definitions.hex_bd.hex_56.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsFinMapsOfForall
import Definitions.hex_6d.hex_f4.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_OneMemKAt
import Definitions.hex_b1.hex_8d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_AntiCols
import Definitions.hex_cb.hex_c3.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_DiagonalBlockOfMatrix
import Definitions.hex_91.hex_fd.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsFinsetAdelicUnitaryPreservesLatticeAlmostA
import Definitions.hex_68.hex_67.Def_Development_AbelianVarietyTheory_Proofs_TwistedOperators_ExistsUnipotentDoubledStabilizerAddsDiagonalBloc
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.LFun GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.KFinLoc
open scoped TensorProduct Matrix
noncomputable section
open GlobalTheory GlobalTheory.DblVacUnip
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]

theorem GlobalTheory.DblVacUnip.uni_mulVec_mem {d : ℕ} (W : Spc F E d) (v : Pl F) (Z : Matrix (Fin d) (Fin d) (AE F E))
    (hZ : ∀ z ∈ GlobalTheory.InertSph.latAt W v, Z *ᵥ z ∈ GlobalTheory.InertSph.latAt W v) :
    ∀ z ∈ GlobalTheory.DblVac.latD W v, uni Z *ᵥ z ∈ GlobalTheory.DblVac.latD W v := by sorry
