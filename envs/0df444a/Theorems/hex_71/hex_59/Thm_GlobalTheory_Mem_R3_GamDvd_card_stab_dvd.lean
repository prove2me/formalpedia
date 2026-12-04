-- Prove2me | Theorems.hex_71.hex_59.Thm_GlobalTheory_Mem_R3_GamDvd_card_stab_dvd
-- name    : GlobalTheory.Mem.R3.GamDvd.card_stab_dvd
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-12-04T12:34:20.806209+00:00
-- url     : https://prove2.me/theorems/71595c3f-8cc6-55aa-b69d-fe4fe3c4b945
-- title:
--   Gam Dvd: card stab dvd
-- statement:
--   The Gam Dvd construction uses the card stab dvd property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StabRatInjective.lean#L45-L47
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/IwasawaDecomposition/StabRatInjective.lean#L45-L47

import Mathlib
import Definitions.hex_2a.hex_58.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_IsAbsIrrCharCompIff
import Definitions.hex_7a.hex_e4.Def_Development_AbelianVarietyTheory_Definitions_AutomorphicMembership_LatAtLattice
import Definitions.hex_f6.hex_1a.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_PrimeToLevelOfDvdTrueDGam
import Definitions.hex_84.hex_9d.Def_Development_AbelianVarietyTheory_Proofs_IwasawaDecomposition_StabRatInjective
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism.BasicNotions Formalism.MainNotions Formalism.L2.Col Formalism.L2.DIV GlobalTheory.Mem GlobalTheory.Mem.Col2 GlobalTheory.Mem.Col2.TC
open GlobalTheory GlobalTheory.Mem GlobalTheory.Mem.R3 GlobalTheory.Mem.R3.GamDvd
attribute [local instance] starE
variable {X : Fields} {n : ℕ} {ST SG : Finset (HeightOneSpectrum (𝓞 X.E))} (Λ : LevFam X.E X.K n SG)

theorem GlobalTheory.Mem.R3.GamDvd.card_stab_dvd (d : DecoSet X.E n ST SG) :
    Nat.card (MulAction.stabilizer (FormG Λ) d) ∣ Nat.card (autO d.1.N) := by sorry
