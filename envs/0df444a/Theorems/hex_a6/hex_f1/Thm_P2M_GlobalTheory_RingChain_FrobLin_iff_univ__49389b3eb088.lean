-- Prove2me | Theorems.hex_a6.hex_f1.Thm_P2M_GlobalTheory_RingChain_FrobLin_iff_univ__49389b3eb088
-- name    : P2M_GlobalTheory_RingChain_FrobLin_iff_univ__49389b3eb088
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:07:59.465094+00:00
-- url     : https://prove2.me/theorems/a6f1cac3-882a-5345-b5f7-cf6d8c616061
-- title:
--   P2 M Global Theory Ring Chain Frob Lin iff univ  49389b3eb088: P2 M Global Theory Ring Chain Frob Lin iff univ  49389b3eb088
-- statement:
--   The P2 M Global Theory Ring Chain Frob Lin iff univ  49389b3eb088 construction uses the P2 M Global Theory Ring Chain Frob Lin iff univ  49389b3eb088 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrob.lean#L140-L141
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsFrob.lean#L140-L141

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_fd.hex_5b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsFrob
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
set_option autoImplicit false
noncomputable section
open GlobalTheory.RingChain GlobalTheory.PerfdLat
open scoped TensorProduct Pointwise ChangeOfRings
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.FrobLin
variable {A : Type} [CommRing A]
variable {p q : ℕ} {M N N' : Type} [AddCommGroup M] [Module A M] [AddCommGroup N] [Module A N] [AddCommGroup N'] [Module A N']

theorem P2M_GlobalTheory_RingChain_FrobLin_iff_univ__49389b3eb088 [Fact p.Prime] (k : ℕ) (σ : M →+ N) : IsFrobLin A p (p ^ k) σ ↔ Univ A p (p ^ k) σ := by sorry

alias «GlobalTheory».«RingChain».«FrobLin».«iff_univ'» := P2M_GlobalTheory_RingChain_FrobLin_iff_univ__49389b3eb088
