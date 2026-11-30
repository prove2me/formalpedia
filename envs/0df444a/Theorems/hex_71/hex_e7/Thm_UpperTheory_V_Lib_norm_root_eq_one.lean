-- Prove2me | Theorems.hex_71.hex_e7.Thm_UpperTheory_V_Lib_norm_root_eq_one
-- name    : UpperTheory.V.Lib.norm_root_eq_one
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-28T02:28:47.805573+00:00
-- url     : https://prove2.me/theorems/71e726e6-3e61-4cd4-9254-94a76f5fffa2
-- title:
--   Lib: norm root eq one
-- statement:
--   The Lib construction uses the norm root eq one property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/IntCrit.lean#L106-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/GaloisLibrary/IntCrit.lean#L106-L129

import Mathlib
import Definitions.hex_ee.hex_c4.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_ExistsPadicAlgClRingEquivComplexCompEqOfCountabl
import Definitions.hex_0b.hex_a6.Def_Development_AbelianVarietyTheory_Proofs_JetHarmonics_MkLeContinuumOfDenseRange
import Definitions.hex_d3.hex_c3.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_GaloisLibrary_IntCrit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Polynomial
open UpperTheory UpperTheory.V UpperTheory.V.Lib
open scoped Matrix

theorem UpperTheory.V.Lib.norm_root_eq_one {Γ k : Type} [Group Γ] [TopologicalSpace Γ] [CompactSpace Γ] [NormedField k] {n : ℕ}
    (r : Γ →* GL (Fin n) k) (hr : Continuous r) (g : Γ) (b : k)
    (hb : (r g : Matrix (Fin n) (Fin n) k).charpoly.IsRoot b) : ‖b‖ = 1 := by sorry
