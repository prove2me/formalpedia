-- Prove2me | Theorems.hex_9f.hex_e9.Thm_P2M_GlobalTheory_UnitsDense_denseRange_embeddings__ffc3bf6180ff
-- name    : P2M_GlobalTheory_UnitsDense_denseRange_embeddings__ffc3bf6180ff
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-03T23:02:56.145381+00:00
-- url     : https://prove2.me/theorems/9fe9a185-5573-509f-8979-b14d6018cae8
-- title:
--   P2 M Global Theory Units Dense dense Range embeddings  ffc3bf6180ff: P2 M Global Theory Units Dense dense Range embeddings  ffc3bf6180ff
-- statement:
--   The P2 M Global Theory Units Dense dense Range embeddings  ffc3bf6180ff construction uses the P2 M Global Theory Units Dense dense Range embeddings  ffc3bf6180ff property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFieldUnitMemOpenArchimedeanUnits.lean#L9-L27
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFieldUnitMemOpenArchimedeanUnits.lean#L9-L27

import Mathlib
import Definitions.hex_b7.hex_b2.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsRapidInf
import Definitions.hex_69.hex_ad.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFieldUnitMemOpenArchimedeanUnits
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain GlobalTheory.CuspRep Matrix
open GlobalTheory GlobalTheory.UnitsDense
variable {E : Type} [Field E] [NumberField E] [IsTotallyComplex E]

theorem P2M_GlobalTheory_UnitsDense_denseRange_embeddings__ffc3bf6180ff : DenseRange fun (x : E) (w : InfinitePlace E) => w.embedding x := by sorry

alias «GlobalTheory».«UnitsDense».«denseRange_embeddings'» := P2M_GlobalTheory_UnitsDense_denseRange_embeddings__ffc3bf6180ff
