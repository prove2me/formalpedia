-- Prove2me | Theorems.hex_b2.hex_a4.Thm_LateralTheory_KummerTheory_incMap_mono
-- name    : LateralTheory.KummerTheory.incMap_mono
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-11-29T19:28:31.990788+00:00
-- url     : https://prove2.me/theorems/b2a43c85-bc10-4ea3-9d22-3a07e496bdcb
-- title:
--   Kummer Theory: inc Map mono
-- statement:
--   The Kummer Theory construction uses the inc Map mono property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SHInsepHensPf.lean#L35-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/EtaleCohomology/KummerTheory/SHInsepHensPf.lean#L35-L42

import Definitions.hex_3c.hex_88.Def_Development_EtaleCohomology_KummerTheory_SHInsepPf
import Definitions.hex_bd.hex_48.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_FiniteMaximalSpectrumOfFiniteOfIsLocalRing
import Definitions.hex_7b.hex_9a.Def_Development_EtaleCohomology_KummerTheory_SHInsepHensPf
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open scoped TensorProduct
open GlobalTheory.EtC IsLocalRing Polynomial
open LateralTheory LateralTheory.KummerTheory

theorem LateralTheory.KummerTheory.incMap_mono {κ K A : Type} [Field κ] [Field K] [Algebra κ K] [CommRing A] [Algebra κ A]
    {L L' : IntermediateField κ K} (h : L ≤ L') {x : A ⊗[κ] K} (hx : x ∈ (incMap κ K A L).range) :
    x ∈ (incMap κ K A L').range := by sorry
