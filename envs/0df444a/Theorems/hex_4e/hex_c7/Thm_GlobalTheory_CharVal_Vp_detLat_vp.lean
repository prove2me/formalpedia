-- Prove2me | Theorems.hex_4e.hex_c7.Thm_GlobalTheory_CharVal_Vp_detLat_vp
-- name    : GlobalTheory.CharVal.Vp.detLat_vp
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-12-03T20:27:02.399126+00:00
-- url     : https://prove2.me/theorems/4ec724af-6a52-568d-996e-177efcbcbc14
-- title:
--   Vp: det Lat vp
-- statement:
--   The Vp construction uses the det Lat vp property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ConjPConjP.lean#L72-L89
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/GlobalInterpolation/ConjPConjP.lean#L72-L89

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

theorem GlobalTheory.CharVal.Vp.detLat_vp (P : HeightOneSpectrum (𝓞 E)) : detLat (vpLat P) = vpIdeal P := by sorry
