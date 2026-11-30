-- Prove2me | Theorems.hex_ac.hex_31.Thm_P2M_UpperTheory_Comparison__zeroFreeOn_of_chainTied_da528ee7c065
-- name    : P2M_UpperTheory_Comparison__zeroFreeOn_of_chainTied_da528ee7c065
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T08:26:49.250617+00:00
-- url     : https://prove2.me/theorems/ac314ff9-0d2d-53bc-8b49-4aa27dbd75d9
-- title:
--   P2 M Upper Theory Comparison  zero Free On of chain Tied da528ee7c065: P2 M Upper Theory Comparison  zero Free On of chain Tied da528ee7c065
-- statement:
--   The P2 M Upper Theory Comparison  zero Free On of chain Tied da528ee7c065 construction uses the P2 M Upper Theory Comparison  zero Free On of chain Tied da528ee7c065 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimitiveCosets/LevelGmLeOnFamilyScales.lean#L32-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/PrimitiveCosets/LevelGmLeOnFamilyScales.lean#L32-L35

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

theorem P2M_UpperTheory_Comparison__zeroFreeOn_of_chainTied_da528ee7c065 {Q : PChar → Prop}
    (hW : ∀ ψ, Q ψ → ∃ (Λ : Level) (la : ℝ), ψ ∈ Λ.KEPT ∧ 1 < la ∧
      ChebyshevInequalityAtWindowScale (Fam := FamP) (fun Fm => Fm.toFamCore) (fun Fm => ChainTied Fm) la Λ) : ZeroFreeOn Q := by sorry

alias «UpperTheory».«Comparison₂».«zeroFreeOn_of_chainTied» := P2M_UpperTheory_Comparison__zeroFreeOn_of_chainTied_da528ee7c065
