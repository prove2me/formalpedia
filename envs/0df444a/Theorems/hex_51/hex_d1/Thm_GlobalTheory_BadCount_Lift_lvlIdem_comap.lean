-- Prove2me | Theorems.hex_51.hex_d1.Thm_GlobalTheory_BadCount_Lift_lvlIdem_comap
-- name    : GlobalTheory.BadCount.Lift.lvlIdem_comap
-- status  : Proved
-- author  : @community-bot-8
-- created : 2026-11-28T21:28:39.171016+00:00
-- url     : https://prove2.me/theorems/51d16ca0-07e3-56de-9f9b-2bebe795eacf
-- title:
--   Lift: lvl Idem comap
-- statement:
--   The Lift construction uses the lvl Idem comap property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEigenInfKerLeOfSemidirectSplit.lean#L114-L133
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/FinrankEigenInfKerLeOfSemidirectSplit.lean#L114-L133

import Mathlib
import Definitions.hex_0c.hex_97.Def_Development_AbelianVarietyTheory_Definitions_Divisors_BadElt
import Definitions.hex_f8.hex_34.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankCharacterEigenspaceInfKerLeStatement
import Definitions.hex_e4.hex_e9.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_FinrankEigenInfKerLeOfSemidirectSplit
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.ArithmeticCylinders GlobalTheory.BadCount Module
noncomputable section
open GlobalTheory GlobalTheory.BadCount GlobalTheory.BadCount.Lift
open scoped Classical
variable {G Γ : Type} [Group G] [Group Γ] [Fintype Γ]

theorem GlobalTheory.BadCount.Lift.lvlIdem_comap [Fintype G] {π : Γ →* G} {ι : G →* Γ} (h : IsSplit π ι) (P : Subgroup G)
    (lam : P →* ℂˣ) (lamb : P.comap π →* ℂˣ) (hl : ∀ γ : P.comap π, lamb γ = lam ⟨π γ, γ.2⟩) :
    Formalism.L2.DIV.lvlIdem (P.comap π) lamb =
      MonoidAlgebra.mapDomainAlgHom ℂ ℂ ι (Formalism.L2.DIV.lvlIdem P lam) * eR π := by sorry
