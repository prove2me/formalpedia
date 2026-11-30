-- Prove2me | Theorems.hex_69.hex_36.Thm_P2M_GlobalTheory_CharFlag_ss_prod__bcc25699ca71
-- name    : P2M_GlobalTheory_CharFlag_ss_prod__bcc25699ca71
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-11-28T15:08:40.219909+00:00
-- url     : https://prove2.me/theorems/6936c880-7428-5820-b6c6-ecccbda98ceb
-- title:
--   P2 M Global Theory Char Flag ss prod  bcc25699ca71: P2 M Global Theory Char Flag ss prod  bcc25699ca71
-- statement:
--   The P2 M Global Theory Char Flag ss prod  bcc25699ca71 construction uses the P2 M Global Theory Char Flag ss prod  bcc25699ca71 property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStableCharacterFlagOfCharpolyFactor.lean#L141-L146
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/ExistsStableCharacterFlagOfCharpolyFactor.lean#L141-L146

import Mathlib
import Definitions.hex_aa.hex_d2.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_SubRepApply
import Definitions.hex_7d.hex_d1.Def_Development_AbelianVarietyTheory_Proofs_CharacterTheory_CharpolyBlockAndInvariantUnderStabilizerNilradic
import Definitions.hex_5c.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_SatakeParameters_AbsIrreducibleConstituentRanksUniqueOfCharpoly
import Definitions.hex_1b.hex_b1.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_ExistsIsSemisimplificationOf
import Definitions.hex_7a.hex_10.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_CharpolyEqOfSemisimplification
import Definitions.hex_c6.hex_6b.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ExistsStableCharacterFlagOfCharpolyFactor
import Theorems.hex_ac.hex_68.Thm_Formalism_GradedWeylDivisibility_CoeffHom_prod

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Polynomial
noncomputable section
open GlobalTheory GlobalTheory.CharFlag
variable {k Γ V : Type} [Field k] [Group Γ] [AddCommGroup V] [Module k V]

theorem P2M_GlobalTheory_CharFlag_ss_prod__bcc25699ca71 {U : Type} [AddCommGroup U] [Module k U] (σ : Representation k Γ V) (τ : Representation k Γ U)
    (hσ : IsSemisimpleModule (MonoidAlgebra k Γ) σ.asModule)
    (hτ : IsSemisimpleModule (MonoidAlgebra k Γ) τ.asModule) :
    IsSemisimpleModule (MonoidAlgebra k Γ) (σ.prod τ).asModule := by sorry

alias «GlobalTheory».«CharFlag».«ss_prod'» := P2M_GlobalTheory_CharFlag_ss_prod__bcc25699ca71
