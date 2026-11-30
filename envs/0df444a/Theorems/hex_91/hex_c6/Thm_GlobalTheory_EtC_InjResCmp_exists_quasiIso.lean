-- Prove2me | Theorems.hex_91.hex_c6.Thm_GlobalTheory_EtC_InjResCmp_exists_quasiIso
-- name    : GlobalTheory.EtC.InjResCmp.exists_quasiIso
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:49:44.249372+00:00
-- url     : https://prove2.me/theorems/91c6372d-819d-5b14-b1d6-1aa20f1f4144
-- title:
--   Inj Res Cmp: exists quasi Iso
-- statement:
--   The Inj Res Cmp construction uses the exists quasi Iso property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleHypercohomologyIsoOfInjectiveResolution.lean#L33-L49
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleHypercohomologyIsoOfInjectiveResolution.lean#L33-L49

import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_13.hex_dc.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleHypercohomologyIsoOfInjectiveResolution
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex GlobalTheory.EtC
noncomputable section
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.InjResCmp
variable {R : Type} [CommRing R]
open DerivedCategory

theorem GlobalTheory.EtC.InjResCmp.exists_quasiIso (M : Shv R) (C : Cx R) (ε : sgl M ⟶ C) [QuasiIso ε] [(res R M).IsKInjective] :
    ∃ u : C ⟶ res R M, QuasiIso u := by sorry
