-- Prove2me | Theorems.hex_af.hex_08.Thm_GlobalTheory_HenselSU_map_smul_ring
-- name    : GlobalTheory.HenselSU.map_smul_ring
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-29T19:00:26.003587+00:00
-- url     : https://prove2.me/theorems/af08d608-f4ee-5e5d-bba0-8447bb1da5fc
-- title:
--   Hensel SU: map smul ring
-- statement:
--   The Hensel SU construction uses the map smul ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HenselLiftSpecialUnitaryMatrix.lean#L31-L32
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HenselLiftSpecialUnitaryMatrix.lean#L31-L32

import Mathlib
import Definitions.hex_5b.hex_ea.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IntLocConjIntLocConj
import Definitions.hex_c9.hex_ec.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HenselLiftSpecialUnitaryMatrix
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice IsDedekindDomain NumberField Matrix
open scoped TensorProduct
open GlobalTheory.TamSU GlobalTheory.SUVol GlobalTheory.UCls GlobalTheory.AdelicU GlobalTheory.TamOne
open GlobalTheory GlobalTheory.HenselSU
variable {R : Type} [CommRing R] {n : Type} [Fintype n] [DecidableEq n]

theorem GlobalTheory.HenselSU.map_smul_ring (c : R →+* R) (w : R) (H : Matrix n n R) : (w • H).map c = c w • H.map c := by sorry
