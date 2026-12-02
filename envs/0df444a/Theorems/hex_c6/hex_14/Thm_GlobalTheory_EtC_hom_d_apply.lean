-- Prove2me | Theorems.hex_c6.hex_14.Thm_GlobalTheory_EtC_hom_d_apply
-- name    : GlobalTheory.EtC.hom_d_apply
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-02T10:24:57.563153+00:00
-- url     : https://prove2.me/theorems/c6146df2-8351-54e7-bb21-02c830dc2bc4
-- title:
--   Et C: hom d apply
-- statement:
--   The Et C construction uses the hom d apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FilteredColimitCohomologyTransportQuasiIso.lean#L7-L9
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FilteredColimitCohomologyTransportQuasiIso.lean#L7-L9

import Mathlib
import Definitions.hex_70.hex_46.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IndEtOfForallFinset
import Definitions.hex_53.hex_2f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FilteredColimitCohomologyTransportQuasiIso
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex TensorProduct GlobalTheory.EtC
open GlobalTheory GlobalTheory.EtC

theorem GlobalTheory.EtC.hom_d_apply {C D : AbCx} (φ : C ⟶ D) (i j : ℤ) (x : C.X i) :
    φ.f j (C.d i j x) = D.d i j (φ.f i x) := by sorry
