-- Prove2me | Theorems.hex_56.hex_26.Thm_GlobalTheory_SkewPairing_eq_zero_of_char
-- name    : GlobalTheory.SkewPairing.eq_zero_of_char
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-12-07T20:57:12.303925+00:00
-- url     : https://prove2.me/theorems/56266579-d9af-5fc3-9f6b-e01f2c01c93a
-- title:
--   Skew Pairing: eq zero of char
-- statement:
--   The Skew Pairing construction uses the eq zero of char property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SkewHermitianTracePairingStandardCharacterPerfec.lean#L34-L41
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DecoratedLatticeProofs/SkewHermitianTracePairingStandardCharacterPerfec.lean#L34-L41

import Mathlib
import Definitions.hex_7b.hex_f1.Def_Development_AbelianVarietyTheory_Definitions_LatticeFrames_IsQuasiFam
import Definitions.hex_d5.hex_2e.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StandardAdelicCharacterLocalComponentNeOne
import Definitions.hex_87.hex_7d.Def_Development_AbelianVarietyTheory_Proofs_DecoratedLatticeProofs_SkewHermitianTracePairingStandardCharacterPerfec
import Theorems.hex_47.hex_50.Thm_Formalism_GradedWeylDivisibility_CoeffHom_algebraMap

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.BasicNotions.TH Formalism.MainNotions.GlobalTheoryTheory.GenusMassVolumes Formalism.MainNotions.StandardLattice Formalism.L2.Theta Formalism.IndefR.Datum MeasureTheory IsDedekindDomain NumberField Matrix
open GlobalTheory.MixModel GlobalTheory.MixPer GlobalTheory.Grow
open scoped TensorProduct
attribute [local instance] Formalism.BasicNotions.Host.cmStar
open GlobalTheory GlobalTheory.SkewPairing
variable {D : D7}

theorem GlobalTheory.SkewPairing.eq_zero_of_char {ψ : AddChar (AF D.host.F) ℂ} (hψ : IsStdChar D ψ (-1)) {q : D.host.F}
    (h : ∀ t : AF D.host.F, ψ (t * algebraMap D.host.F (AF D.host.F) q) = 1) : q = 0 := by sorry
