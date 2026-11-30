-- Prove2me | Theorems.hex_a0.hex_a5.Thm_GlobalTheory_EtC_CupSpec_isZero_chains
-- name    : GlobalTheory.EtC.CupSpec.isZero_chains
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:08:03.393168+00:00
-- url     : https://prove2.me/theorems/a0a5324d-5282-54c5-bc7b-954dd7b2bba0
-- title:
--   Cup Spec: is Zero chains
-- statement:
--   The Cup Spec construction uses the is Zero chains property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsZeroChains.lean#L58-L61
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsZeroChains.lean#L58-L61

import Mathlib
import Definitions.hex_47.hex_fc.Def_Development_AbelianVarietyTheory_Definitions_Divisors_SecClass
import Definitions.hex_d8.hex_43.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsZeroChains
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
open GlobalTheory GlobalTheory.EtC GlobalTheory.EtC.CupSpec
variable {R : Type} [CommRing R]

theorem GlobalTheory.EtC.CupSpec.isZero_chains (E : Spc) (p : ℤ) (hp : 0 < p) : IsZero (((chains R).obj E).X p) := by sorry
