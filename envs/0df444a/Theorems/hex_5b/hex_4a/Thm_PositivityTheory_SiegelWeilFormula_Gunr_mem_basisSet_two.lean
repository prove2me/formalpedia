-- Prove2me | Theorems.hex_5b.hex_4a.Thm_PositivityTheory_SiegelWeilFormula_Gunr_mem_basisSet_two
-- name    : PositivityTheory.SiegelWeilFormula.Gunr.mem_basisSet_two
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-06T02:36:27.342618+00:00
-- url     : https://prove2.me/theorems/5b4aed8b-bf86-5d4e-bf2c-ba592373bb99
-- title:
--   Gunr: mem basis Set two
-- statement:
--   The Gunr construction uses the mem basis Set two property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/UnramifiedWhittaker/NormLeOneIffMem.lean#L17-L19
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/UnramifiedWhittaker/NormLeOneIffMem.lean#L17-L19

import Definitions.hex_45.hex_f4.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_AlmostGoodOf
import Definitions.hex_db.hex_86.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_UnramifiedWhittaker_NormLeOneIffMem
import Theorems.hex_02.hex_ef.Thm_ReciprocityTheory_L2DbarEstimates_Ck_d

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.Gunr
open HeckeCharacterZeroLocus.SiegelWeilU NumberField IsDedekindDomain MeasureTheory PositivityTheory.PfSWUS.Loc PositivityTheory.SiegelWeilFormula.Gen Filter
open scoped TensorProduct
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E]
omit [NumberField F] [NumberField E]

theorem PositivityTheory.SiegelWeilFormula.Gunr.mem_basisSet_two (σ : E →ₐ[F] E) {d : ℕ} (bs : Module.Basis (Fin d) F E) : (2 : F)⁻¹ ∈ basisSet σ bs := by sorry
