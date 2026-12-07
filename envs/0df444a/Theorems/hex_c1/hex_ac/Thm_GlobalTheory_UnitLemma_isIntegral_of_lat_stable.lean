-- Prove2me | Theorems.hex_c1.hex_ac.Thm_GlobalTheory_UnitLemma_isIntegral_of_lat_stable
-- name    : GlobalTheory.UnitLemma.isIntegral_of_lat_stable
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-12-05T19:12:11.071492+00:00
-- url     : https://prove2.me/theorems/c1acef7a-96b6-53fc-9281-fb21f6f04a88
-- title:
--   Unit Lemma: is Integral of lat stable
-- statement:
--   The Unit Lemma construction uses the is Integral of lat stable property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOfPreservesFullLattice.lean#L25-L52
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/IsIntegralOfPreservesFullLattice.lean#L25-L52

import Mathlib
import Definitions.hex_05.hex_c4.Def_Development_AbelianVarietyTheory_Definitions_NonGaloisDescent_LinearDescent
import Definitions.hex_c2.hex_40.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GaloisRepOfPolarizedCuspidal
import Definitions.hex_c4.hex_01.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_MulMat
import Definitions.hex_4c.hex_4b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsIntegralOfPreservesFullLattice
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField GlobalTheory.UnitaryBC IsDedekindDomain Matrix Polynomial GlobalTheory.CuspRep Formalism.UG GlobalTheory.BCT
open scoped Classical
open GlobalTheory GlobalTheory.UnitLemma

theorem GlobalTheory.UnitLemma.isIntegral_of_lat_stable : ∀ (K : GlobalTheory.UnitLemma.UQ) (B : GlobalTheory.UnitLemma.InvAlg K) (u : B.A)
    (L : Submodule K.O B.A), GlobalTheory.UnitLemma.IsLat K.O K.E L → (∀ z ∈ L, u * z ∈ L) → IsIntegral K.O u := by sorry
