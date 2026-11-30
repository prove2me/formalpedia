-- Prove2me | Theorems.hex_5d.hex_56.Thm_GlobalTheory_CuspRep_LocUniq_isLocComp_unique
-- name    : GlobalTheory.CuspRep.LocUniq.isLocComp_unique
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T15:17:15.317948+00:00
-- url     : https://prove2.me/theorems/5d561134-3756-40f2-a541-d8d71e521136
-- title:
--   Loc Uniq: is Loc Comp unique
-- statement:
--   The Loc Uniq construction uses the is Loc Comp unique property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EquivOfISupRange.lean#L110-L129
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/EquivOfISupRange.lean#L110-L129

import Mathlib
import Definitions.hex_03.hex_fd.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_ExpoConjOfIsCsd
import Definitions.hex_b7.hex_e0.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_EquivOfISupRange
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain MeasureTheory Formalism.L2.Host GlobalTheory.CuspRep Matrix
open GlobalTheory GlobalTheory.CuspRep GlobalTheory.CuspRep.LocUniq
variable {E : Type} [Field E] [NumberField E] {a : ℕ}
variable [IsTotallyComplex E]

theorem GlobalTheory.CuspRep.LocUniq.isLocComp_unique (π : CuspSub E a) (w : HeightOneSpectrum (𝓞 E))
    (σ σ' : SmIrr (GL (Fin a) (w.adicCompletion E))) (h : π.IsLocComp w σ) (h' : π.IsLocComp w σ') :
    Nonempty (σ.ρ.Equiv σ'.ρ) := by sorry
