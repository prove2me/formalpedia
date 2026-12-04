-- Prove2me | Theorems.hex_ba.hex_ab.Thm_P2M_GlobalTheory_SymLevelDatum_intAt_sum__82d10012e115
-- name    : P2M_GlobalTheory_SymLevelDatum_intAt_sum__82d10012e115
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-03T21:55:26.997294+00:00
-- url     : https://prove2.me/theorems/baab97d7-0573-547e-bdf8-0d7e518e8831
-- title:
--   P2 M Global Theory Sym Level Datum int At sum  82d10012e115: P2 M Global Theory Sym Level Datum int At sum  82d10012e115
-- statement:
--   The P2 M Global Theory Sym Level Datum int At sum  82d10012e115 construction uses the P2 M Global Theory Sym Level Datum int At sum  82d10012e115 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricLevelTypePrimeDatumLocallySmall.lean#L19-L20
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/SymmetricLevelTypePrimeDatumLocallySmall.lean#L19-L20

import Mathlib
import Definitions.hex_ae.hex_c9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CosetRefinement
import Definitions.hex_35.hex_23.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_LambdaCharMulInvEqOne
import Definitions.hex_c4.hex_68.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SymmetricLevelTypePrimeDatumLocallySmall
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.DIV Formalism.L2.Col Formalism.L2.Ker GlobalTheory.IndefiniteRowSideFullHecke.PlaceLogThetaBounds GlobalTheory.ColNorms
open scoped ComplexOrder
open GlobalTheory
open GlobalTheory.SymLevelDatum
open Formalism.L2.Col.Loc Formalism.L2.Col.LocE GlobalTheory.RowTypeInv
variable {E : Type} [Field E] [NumberField E] [StarRing E] (P : HeightOneSpectrum (𝓞 E)) (q : ℕ)
omit [StarRing E]

theorem P2M_GlobalTheory_SymLevelDatum_intAt_sum__82d10012e115 {ι : Type*} (s : Finset ι) (f : ι → E) (hf : ∀ i ∈ s, IntAt P (f i)) : IntAt P (∑ i ∈ s, f i) := by sorry

alias «GlobalTheory».«SymLevelDatum».«intAt_sum'» := P2M_GlobalTheory_SymLevelDatum_intAt_sum__82d10012e115
