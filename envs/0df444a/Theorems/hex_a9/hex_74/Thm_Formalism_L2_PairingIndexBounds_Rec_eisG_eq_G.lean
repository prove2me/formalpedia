-- Prove2me | Theorems.hex_a9.hex_74.Thm_Formalism_L2_PairingIndexBounds_Rec_eisG_eq_G
-- name    : Formalism.L2.PairingIndexBounds.Rec.eisG_eq_G
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-03T08:22:07.914591+00:00
-- url     : https://prove2.me/theorems/a9747eab-3018-5330-96e6-5e5f9270a4fb
-- title:
--   Rec: eis G eq G
-- statement:
--   The Rec construction uses the eis G eq G property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/RecursiveLatticeMembership/MemLamOfIff.lean#L13-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/LocalToGlobal/PairingIndexBounds/HalvesRecursion/RecursiveLatticeMembership/MemLamOfIff.lean#L13-L29

import Definitions.hex_8e.hex_62.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_Statement
import Definitions.hex_be.hex_80.Def_Formalism_LocalToGlobal_TorsionIntegrality_EisensteinTranslationProducts_EllipticOnePole
import Definitions.hex_4e.hex_b6.Def_Formalism_LocalRingCardinality_SpanPowerMembership_ExampleLayerExistsGenerators
import Definitions.hex_cb.hex_38.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_Principal
import Definitions.hex_7f.hex_a6.Def_Formalism_FrobeniusOrbits_FrobeniusOrbitsProofs_SplitK
import Definitions.hex_63.hex_55.Def_Formalism_LocalToGlobal_PairingIndexBounds_HalvesRecursion_RecursiveLatticeMembership_MemLamOfIff
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.L2 Formalism.L2.PairingIndexBounds Formalism.L2.PairingIndexBounds.Rec
open NumberField Formalism.BasicNotions Formalism.MainNotions.TaylorLogMetric

theorem Formalism.L2.PairingIndexBounds.Rec.eisG_eq_G (Λ : AddSubgroup ℂ) (L : PeriodPair) (h : ∀ w : ℂ, w ∈ Λ ↔ w ∈ L.lattice) (k : ℕ)
    (hk : 0 < k) : eisG Λ k = L.G (2 * k) := by sorry
