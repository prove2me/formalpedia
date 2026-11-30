-- Prove2me | Theorems.hex_6e.hex_ea.Thm_GlobalTheory_EtC_InjResCmp_cpush_homotopy
-- name    : GlobalTheory.EtC.InjResCmp.cpush_homotopy
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-29T20:49:07.029834+00:00
-- url     : https://prove2.me/theorems/6eea94a7-c144-5364-b70c-29566373698a
-- title:
--   Inj Res Cmp: cpush homotopy
-- statement:
--   The Inj Res Cmp construction uses the cpush homotopy property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleHypercohomologyIsoOfInjectiveResolution.lean#L21-L30
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/EtaleHypercohomologyIsoOfInjectiveResolution.lean#L21-L30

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

theorem GlobalTheory.EtC.InjResCmp.cpush_homotopy (K : Cx R) {I J : Cx R} {f g : I ⟶ J} (h : Homotopy f g) (n : ℤ) (x : CohomologyClass K I n) :
    cpush K f n x = cpush K g n x := by sorry
