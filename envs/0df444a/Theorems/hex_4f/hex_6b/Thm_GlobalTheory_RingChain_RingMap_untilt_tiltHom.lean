-- Prove2me | Theorems.hex_4f.hex_6b.Thm_GlobalTheory_RingChain_RingMap_untilt_tiltHom
-- name    : GlobalTheory.RingChain.RingMap.untilt_tiltHom
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T19:00:21.501494+00:00
-- url     : https://prove2.me/theorems/4f6b30be-fbeb-5aab-8728-48ff68512930
-- title:
--   Ring Map: untilt tilt Hom
-- statement:
--   The Ring Map construction uses the untilt tilt Hom property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingChainMap.lean#L35-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/RingChainMap.lean#L35-L43

import Mathlib
import Definitions.hex_d0.hex_21.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsRingRChain
import Definitions.hex_6b.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_InjectiveOfCompEqSmul
import Definitions.hex_36.hex_ee.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_EqZeroOfThetaPhiInv
import Definitions.hex_73.hex_ac.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_RingChainMap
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
open CategoryTheory WittVector
open scoped TensorProduct Pointwise ChangeOfRings
open GlobalTheory GlobalTheory.RingChain GlobalTheory.RingChain.RingMap
open GlobalTheory.PDivGroup GlobalTheory.Sandwich GlobalTheory.IndefiniteRowSideFullHecke.EpsilonPairingZeta GlobalTheory.Published GlobalTheory.PerfdLat
variable {O O' : Type} [CommRing O] [CommRing O'] (p : ℕ) [Fact p.Prime] [Fact ¬IsUnit (p : O)] [Fact ¬IsUnit (p : O')]
variable [IsAdicComplete (Ideal.span {(p : O)}) O] [IsAdicComplete (Ideal.span {(p : O')}) O']

theorem GlobalTheory.RingChain.RingMap.untilt_tiltHom (σ : O →+* O') (x : PreTilt O p) : (tiltHom p σ x).untilt = σ x.untilt := by sorry
