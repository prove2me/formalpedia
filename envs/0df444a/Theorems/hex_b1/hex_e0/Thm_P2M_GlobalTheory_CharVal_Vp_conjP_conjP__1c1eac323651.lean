-- Prove2me | Theorems.hex_b1.hex_e0.Thm_P2M_GlobalTheory_CharVal_Vp_conjP_conjP__1c1eac323651
-- name    : P2M_GlobalTheory_CharVal_Vp_conjP_conjP__1c1eac323651
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-03T11:03:30.860058+00:00
-- url     : https://prove2.me/theorems/b1e055c1-daac-50ed-89f5-1fef9d26b3df
-- title:
--   P2 M Global Theory Char Val Vp conj P conj P  1c1eac323651: P2 M Global Theory Char Val Vp conj P conj P  1c1eac323651
-- statement:
--   The P2 M Global Theory Char Val Vp conj P conj P  1c1eac323651 construction uses the P2 M Global Theory Char Val Vp conj P conj P  1c1eac323651 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ConjPConjP.lean#L9-L11
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ConjPConjP.lean#L9-L11

import Mathlib
import Definitions.hex_06.hex_5c.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_MaxVSpanSingleton
import Definitions.hex_85.hex_81.Def_Development_AbelianVarietyTheory_Proofs_GlobalInterpolation_ConjPConjP
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.HermitianLatticesTheory Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker Formalism.MainNotions GlobalTheory.CharVal GlobalTheory.IndefiniteRowSideFullHecke.CharacterValuation
open nonZeroDivisors
noncomputable section
open GlobalTheory GlobalTheory.CharVal GlobalTheory.CharVal.Vp
variable {E : Type} [Field E] [NumberField E] [StarRing E]

theorem P2M_GlobalTheory_CharVal_Vp_conjP_conjP__1c1eac323651 (P : HeightOneSpectrum (𝓞 E)) : conjPrime₂ (conjPrime₂ P) = P := by sorry

alias «GlobalTheory».«CharVal».«Vp».«conjP_conjP'» := P2M_GlobalTheory_CharVal_Vp_conjP_conjP__1c1eac323651
