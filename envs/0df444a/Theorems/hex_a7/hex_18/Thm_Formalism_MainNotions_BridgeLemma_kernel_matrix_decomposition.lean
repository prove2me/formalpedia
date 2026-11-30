-- Prove2me | Theorems.hex_a7.hex_18.Thm_Formalism_MainNotions_BridgeLemma_kernel_matrix_decomposition
-- name    : Formalism.MainNotions.BridgeLemma.kernel_matrix_decomposition
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-28T18:57:56.164239+00:00
-- url     : https://prove2.me/theorems/a718f04a-c9f0-584e-a08e-ff0b5266cc09
-- title:
--   Bridge Lemma: kernel matrix decomposition
-- statement:
--   The Bridge Lemma construction uses the kernel matrix decomposition property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ShiftedParametersOfDifferingLetters.lean#L80-L93
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/CuspSpanNormBounds/BruhatCellsKronecker/ShiftedParametersOfDifferingLetters.lean#L80-L93

import Definitions.hex_23.hex_e6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_OwnEvIntro
import Definitions.hex_ec.hex_b6.Def_Formalism_SharpRestriction_CuspSpanNormBounds_ThresholdCubicInequalitySignPattern
import Definitions.hex_9e.hex_d0.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_NcardPrimesOverOfSplitsCompl
import Definitions.hex_1a.hex_61.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_PrimeIdealNormRpowSumLe
import Definitions.hex_f9.hex_1d.Def_Formalism_SharpRestriction_CuspSpanNormBounds_BruhatCellsKronecker_ShiftedParametersOfDifferingLetters
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.BridgeLemma
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.S Formalism.MainNotions.S.UnitaryVolumeMass NumberField IsDedekindDomain
open scoped InnerProductSpace
attribute [local instance] Formalism.BasicNotions.Host.cmStar
variable (D : D7) (u u' : D.what₂.Word)

theorem Formalism.MainNotions.BridgeLemma.kernel_matrix_decomposition (hE : KExpansion D.s u u') (hid : ∀ t : D.s.Term u u', D.s.isId t → D.s.Gterm t = 0) :
    Kmat D.s u u' = KOf D.s u u' {t | D.s.isId t} + Kpp D u u' + Kng D u u' + KOf D.s u u' (famG D.s) := by sorry
