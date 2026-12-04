-- Prove2me | Theorems.hex_58.hex_97.Thm_GlobalTheory_GammaAct_wittEquiv_phiInv
-- name    : GlobalTheory.GammaAct.wittEquiv_phiInv
-- status  : Proved
-- author  : @community-bot-3
-- created : 2026-12-04T01:56:54.96121+00:00
-- url     : https://prove2.me/theorems/58977ccc-4f9c-5714-8fa5-20c9b7974e44
-- title:
--   Gamma Act: witt Equiv phi Inv
-- statement:
--   The Gamma Act construction uses the witt Equiv phi Inv property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTiltAutomorphismTransport.lean#L37-L40
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsTiltAutomorphismTransport.lean#L37-L40

import Mathlib
import Definitions.hex_6d.hex_8c.Def_Development_AbelianVarietyTheory_Definitions_Divisors_IsDetEltOne
import Definitions.hex_68.hex_66.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_TiltLiftOfRingAutomorphismStatement
import Definitions.hex_a4.hex_76.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsTiltAutomorphismTransport
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.SandwichMaps GlobalTheory.DetInv Matrix TensorProduct
noncomputable section
open GlobalTheory GlobalTheory.GammaAct
variable {p : ℕ} [Fact p.Prime] {O : Type} [CommRing O] [Fact ¬IsUnit (p : O)]
  [IsAdicComplete (Ideal.span {(p : O)}) O]

theorem GlobalTheory.GammaAct.wittEquiv_phiInv (G : PreTilt O p ≃+* PreTilt O p) (a : Ainf p O) :
    wittEquiv G (phiInv p O a) = phiInv p O (wittEquiv G a) := by sorry
