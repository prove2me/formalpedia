-- Prove2me | Theorems.hex_92.hex_99.Thm_GlobalTheory_LeviBlockExponentLocal_norm_val_absPow
-- name    : GlobalTheory.LeviBlockExponentLocal.norm_val_absPow
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T03:02:14.24517+00:00
-- url     : https://prove2.me/theorems/9299bc76-93db-5f49-a399-ebf36c93c838
-- title:
--   Levi Block Exponent Local: norm val abs Pow
-- statement:
--   The Levi Block Exponent Local construction uses the norm val abs Pow property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SizeMatrixCharacterLeviBlockExists.lean#L12-L13
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SizeMatrixCharacterLeviBlockExists.lean#L12-L13

import Definitions.hex_16.hex_85.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CellFunctorOfCharCentral
import Definitions.hex_37.hex_23.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SizeMatrixCharacterLeviBlockExists
import Theorems.hex_3d.hex_7e.Thm_ReciprocityTheory_L2DbarEstimates_Ck_re

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.AdelicU GlobalTheory.SmGL GlobalTheory.PRep GlobalTheory.SplitWeil GlobalTheory.LeviBlockExponent GlobalTheory.LeviBlockExponentLocal GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.UAut GlobalTheory.SiegelSet GlobalTheory.ThK.SquareIntegrability
noncomputable section
open GlobalTheory GlobalTheory.LeviBlockExponentLocal
variable {k : Type} [Field k] [ValuativeRel k] [TopologicalSpace k] [IsNonarchimedeanLocalField k]

theorem GlobalTheory.LeviBlockExponentLocal.norm_val_absPow (z : ℂ) (u : kˣ) : ‖((absPow k z u : ℂˣ) : ℂ)‖ = nabs k u ^ z.re := by sorry
