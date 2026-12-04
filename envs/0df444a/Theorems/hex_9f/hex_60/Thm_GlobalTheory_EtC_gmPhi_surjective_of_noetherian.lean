-- Prove2me | Theorems.hex_9f.hex_60.Thm_GlobalTheory_EtC_gmPhi_surjective_of_noetherian
-- name    : GlobalTheory.EtC.gmPhi_surjective_of_noetherian
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T01:45:06.571133+00:00
-- url     : https://prove2.me/theorems/9f60e765-9556-5efb-8ae7-140b5b9341d3
-- title:
--   Et C: gm Phi surjective of noetherian
-- statement:
--   The Et C construction uses the gm Phi surjective of noetherian property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaCountCompactFinite.lean#L111-L128
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ThetaCountCompactFinite.lean#L111-L128

import Mathlib
import Definitions.hex_e3.hex_8f.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PullSpMapComp
import Definitions.hex_62.hex_92.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EtaleCohomologyTwistedFilteredColimitContinuityStatement
import Definitions.hex_b9.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_CupChernKummerPullbackNaturalityStatement
import Definitions.hex_d0.hex_d8.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_StrictlyHenselianIsColimit
import Definitions.hex_08.hex_86.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_IsIndEtaleOfEtaleOfIsIndEtale
import Definitions.hex_dc.hex_09.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ThetaCountCompactFinite
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Limits AlgebraicGeometry Opposite GlobalTheory.EtC
open scoped TensorProduct
noncomputable section
open GlobalTheory.EtC.GmPhiNoeth

theorem GlobalTheory.EtC.gmPhi_surjective_of_noetherian : ∀ (q : ℕ) [NeZero q],
    (∀ (A : Type) [CommRing A] [IsNoetherianRing A], SH A → IsUnit (q : A) → ∀ i : ℤ,
      Function.Surjective (gmPhi q A i)) →
    ∀ (A : Type) [CommRing A], SH A → IsUnit (q : A) → ∀ i : ℤ, Function.Surjective (gmPhi q A i) := by sorry
