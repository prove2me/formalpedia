-- Prove2me | Theorems.hex_81.hex_a3.Thm_GlobalTheory_EtC_rAug_f_zero
-- name    : GlobalTheory.EtC.rAug_f_zero
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-11-29T20:54:16.354163+00:00
-- url     : https://prove2.me/theorems/81a3fb52-d45a-5426-a13b-a278cf9704b1
-- title:
--   Et C: r Aug f zero
-- statement:
--   The Et C construction uses the r Aug f zero property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrPreservesHomology.lean#L114-L121
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RestrPreservesHomology.lean#L114-L121

import Mathlib
import Definitions.hex_e0.hex_e8.Def_Development_AbelianVarietyTheory_Definitions_Divisors_DivisorSupportCondition
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_ca.hex_a1.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_LiftHom
import Definitions.hex_69.hex_6a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RestrPreservesHomology
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open CategoryTheory Limits AlgebraicGeometry Opposite CochainComplex CochainComplex.HomComplex
open GlobalTheory GlobalTheory.EtC
variable {R S : Type} [CommRing R] [CommRing S]

theorem GlobalTheory.EtC.rAug_f_zero (φ : R →+* S) {F : Shv S} {C : Cx S} (ε : sgl F ⟶ C) (U : Scheme.{0}) (a : Sec F U) :
    Sec.map ((rAug φ ε).f 0) (Sec.map (sglι ((restr φ).obj F)) (show Sec ((restr φ).obj F) U from a)) =
      (show Sec ((restr φ).obj (C.X 0)) U from Sec.map (ε.f 0) (Sec.map (sglι F) a)) := by sorry
