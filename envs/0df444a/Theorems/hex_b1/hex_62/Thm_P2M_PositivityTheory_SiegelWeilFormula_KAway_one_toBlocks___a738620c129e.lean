-- Prove2me | Theorems.hex_b1.hex_62.Thm_P2M_PositivityTheory_SiegelWeilFormula_KAway_one_toBlocks___a738620c129e
-- name    : P2M_PositivityTheory_SiegelWeilFormula_KAway_one_toBlocks___a738620c129e
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-12T12:04:22.342546+00:00
-- url     : https://prove2.me/theorems/b16272a3-de73-5ef2-a83c-8676cbf657bd
-- title:
--   P2 M Positivity Theory Siegel Weil Formula KAway one to Blocks   a738620c129e: P2 M Positivity Theory Siegel Weil Formula KAway one to Blocks   a738620c129e
-- statement:
--   The P2 M Positivity Theory Siegel Weil Formula KAway one to Blocks   a738620c129e construction uses the P2 M Positivity Theory Siegel Weil Formula KAway one to Blocks   a738620c129e property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AwayActions/InFrameInvOf.lean#L30-L31
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/CoreStatements/AutomorphicKernels/SiegelWeilFormula/AwayActions/InFrameInvOf.lean#L30-L31

import Definitions.hex_dd.hex_1a.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_IsUnitDetInFrame
import Definitions.hex_25.hex_f2.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_Imports
import Definitions.hex_68.hex_70.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_SigmaSigma
import Definitions.hex_1a.hex_33.Def_Development_WeilBound_CoreStatements_AutomorphicKernels_SiegelWeilFormula_AwayActions_InFrameInvOf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct Matrix
open NumberField Matrix Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes GlobalTheory.WeilM GlobalTheory.AdelicU GlobalTheory.IndefiniteRowSideFullHecke.WeilTensorModels GlobalTheory.ThK.Dbl
open PositivityTheory PositivityTheory.SiegelWeilFormula PositivityTheory.SiegelWeilFormula.KAway
variable {F E : Type} [Field F] [NumberField F] [Field E] [NumberField E] [Algebra F E] {σ : E →ₐ[F] E}

theorem P2M_PositivityTheory_SiegelWeilFormula_KAway_one_toBlocks___a738620c129e {n : ℕ} : (1 : Matrix (Fin n ⊕ Fin n) (Fin n ⊕ Fin n) (AE F E)).toBlocks₁₂ = 0 := by sorry

alias «PositivityTheory».«SiegelWeilFormula».«KAway».«one_toBlocks₁₂» := P2M_PositivityTheory_SiegelWeilFormula_KAway_one_toBlocks___a738620c129e
