-- Prove2me | Theorems.hex_8b.hex_29.Thm_PositivityTheory_Sph_M2_asmT_mul
-- name    : PositivityTheory.Sph.M2.asmT_mul
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-12-04T14:15:20.66727+00:00
-- url     : https://prove2.me/theorems/8b291600-7d91-5504-89f6-c85950899e32
-- title:
--   M2: asm T mul
-- statement:
--   The M2 construction uses the asm T mul property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/OrdDetUniformizerImageEq.lean#L53-L59
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/WeilBound/ThetaLifts/SphericalLattices/OrdDetUniformizerImageEq.lean#L53-L59

import Definitions.hex_ce.hex_b4.Def_Development_WeilBound_ThetaLifts_SphericalLattices_LocCommSt
import Definitions.hex_c5.hex_68.Def_Development_AbelianVarietyTheory_Proofs_FlagMeasures_HaarInvVolumeConjModularCharacterStatement
import Definitions.hex_c2.hex_56.Def_Development_WeilBound_ThetaLifts_SphericalLattices_OrdDetUniformizerImageEq
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open PositivityTheory PositivityTheory.Sph PositivityTheory.Sph.M2
open Matrix Formalism.UG GlobalTheory.CompanionTheory.VacLoc.BigCellLocal
open scoped Pointwise
variable {L : Type} [Field L] [Valued L (WithZero (Multiplicative ℤ))]
variable {c : L →+* L} {m : ℕ}

theorem PositivityTheory.Sph.M2.asmT_mul (a : GL (Fin m ⊕ Fin m) L) {b : GL (Fin m ⊕ Fin m) L} (hb : b ∈ PW L c m) :
    asmT (a * b) = asmT a * asmT b := by sorry
