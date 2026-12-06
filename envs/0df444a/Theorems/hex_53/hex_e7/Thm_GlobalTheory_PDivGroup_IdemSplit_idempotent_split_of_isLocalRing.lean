-- Prove2me | Theorems.hex_53.hex_e7.Thm_GlobalTheory_PDivGroup_IdemSplit_idempotent_split_of_isLocalRing
-- name    : GlobalTheory.PDivGroup.IdemSplit.idempotent_split_of_isLocalRing
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-04T04:46:29.800488+00:00
-- url     : https://prove2.me/theorems/53e76a38-2dba-566d-a07e-c8e421b59720
-- title:
--   Idem Split: idempotent split of is Local Ring
-- statement:
--   The Idem Split construction uses the idempotent split of is Local Ring property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankRangeBaseChangeOfIdem.lean#L126-L198
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankRangeBaseChangeOfIdem.lean#L126-L198

import Mathlib
import Definitions.hex_fd.hex_45.Def_Development_AbelianVarietyTheory_Definitions_Divisors_GhostFrobenius
import Definitions.hex_fa.hex_39.Def_Development_AbelianVarietyTheory_Definitions_Divisors_ToBaseChangePtsBijective
import Definitions.hex_ae.hex_e6.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsHopfIdealKerIdealOfBialgHom
import Definitions.hex_91.hex_5d.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerAppEqBialgHomKernelIdealOfIdempotents
import Definitions.hex_3f.hex_27.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_KerIdealFinrankEqPowOfIdempotent
import Definitions.hex_08.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_IsCocommOfSurjective
import Definitions.hex_ad.hex_90.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FactorClosedImmersion
import Definitions.hex_db.hex_02.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankRangeBaseChangeOfIdem
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open CategoryTheory Opposite Matrix GlobalTheory GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.PDivLat
open TensorProduct Coalgebra Bialgebra GlobalTheory.PDiv
set_option autoImplicit false
noncomputable section
open GlobalTheory GlobalTheory.PDivGroup GlobalTheory.PDivGroup.IdemSplit
variable (p : ℕ) [Fact p.Prime] (O : Type) [CommRing O] [IsLocalRing O]

theorem GlobalTheory.PDivGroup.IdemSplit.idempotent_split_of_isLocalRing (G : PDivGroup p O) (u : G ⟶ G) (hu : u ≫ u = u) :
    ∃ (H : PDivGroup p O) (i : H ⟶ G) (q : G ⟶ H), i ≫ q = 𝟙 H ∧ q ≫ i = u := by sorry
