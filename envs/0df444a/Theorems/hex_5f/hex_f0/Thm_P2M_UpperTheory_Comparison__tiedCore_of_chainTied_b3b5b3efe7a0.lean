-- Prove2me | Theorems.hex_5f.hex_f0.Thm_P2M_UpperTheory_Comparison__tiedCore_of_chainTied_b3b5b3efe7a0
-- name    : P2M_UpperTheory_Comparison__tiedCore_of_chainTied_b3b5b3efe7a0
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-28T15:23:05.619438+00:00
-- url     : https://prove2.me/theorems/5ff0b424-20eb-5b68-a091-52e8be217dff
-- title:
--   P2 M Upper Theory Comparison  tied Core of chain Tied b3b5b3efe7a0: P2 M Upper Theory Comparison  tied Core of chain Tied b3b5b3efe7a0
-- statement:
--   The P2 M Upper Theory Comparison  tied Core of chain Tied b3b5b3efe7a0 construction uses the P2 M Upper Theory Comparison  tied Core of chain Tied b3b5b3efe7a0 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimitiveCosets/LevelGmLeOnFamilyScales.lean#L13-L26
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimitiveCosets/LevelGmLeOnFamilyScales.lean#L13-L26

import Definitions.hex_fc.hex_6d.Def_Development_AutomorphicArithmetic_PrimitiveCosets_WindowInequalityOfArtinInputs
import Definitions.hex_f2.hex_51.Def_Formalism_SharpRestriction_GlobalSchurBounds_TieGlobal
import Definitions.hex_05.hex_60.Def_Formalism_SharpRestriction_RamificationFrobenius_TotientGaloisClasses_FrameFacts
import Definitions.hex_c4.hex_fc.Def_Development_AutomorphicArithmetic_PrimitiveCosets_LevelGmLeOnFamilyScales
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open UpperTheory UpperTheory.Comparison₂
open Formalism.HC Formalism.MainNotions Formalism.BasicNotions

theorem P2M_UpperTheory_Comparison__tiedCore_of_chainTied_b3b5b3efe7a0 {eps : ℝ} (Fm : FamP eps) (eD eL K cHH eK CL x : ℝ) (h : ChainTied Fm eD eL K cHH eK CL x) :
    FamCoreConstantBounds Fm.toFamCore eD eL K cHH eK x := by sorry

alias «UpperTheory».«Comparison₂».«tiedCore_of_chainTied» := P2M_UpperTheory_Comparison__tiedCore_of_chainTied_b3b5b3efe7a0
