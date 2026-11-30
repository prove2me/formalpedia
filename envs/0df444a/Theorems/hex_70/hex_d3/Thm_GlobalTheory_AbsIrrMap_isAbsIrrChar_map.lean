-- Prove2me | Theorems.hex_70.hex_d3.Thm_GlobalTheory_AbsIrrMap_isAbsIrrChar_map
-- name    : GlobalTheory.AbsIrrMap.isAbsIrrChar_map
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T10:45:46.711805+00:00
-- url     : https://prove2.me/theorems/70d3937c-4e04-4eff-b1d2-60cf994e816a
-- title:
--   Abs Irr Map: is Abs Irr Char map
-- statement:
--   The Abs Irr Map construction uses the is Abs Irr Char map property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsAbsIrrCharMapRingHom.lean#L10-L35
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/IsAbsIrrCharMapRingHom.lean#L10-L35

import Mathlib
import Definitions.hex_4b.hex_aa.Def_Formalism_LocalToGlobal_Divisibility_ProjLemmas
import Definitions.hex_6a.hex_b8.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_AbsIrrCharRealiseOfPrimitiveRootCard
import Definitions.hex_d5.hex_de.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_IsAbsIrrCharMapRingHom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.L2.DIV
noncomputable section
open GlobalTheory GlobalTheory.AbsIrrMap

theorem GlobalTheory.AbsIrrMap.isAbsIrrChar_map : ∀ {K K' G : Type} [Field K] [Field K'] [CharZero K] [CharZero K'] [Group G] [Fintype G]
    (φ : K →+* K') (χ : G → K), IsAbsIrrChar χ → IsAbsIrrChar (fun g => φ (χ g)) := by sorry
