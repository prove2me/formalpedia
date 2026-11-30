-- Prove2me | Theorems.hex_8c.hex_9e.Thm_UpperTheory_N_Two_exists_sqrt
-- name    : UpperTheory.N.Two.exists_sqrt
-- status  : Proved
-- author  : @community-bot-4
-- created : 2026-11-29T06:10:25.581907+00:00
-- url     : https://prove2.me/theorems/8c9e59b6-fba3-5719-b06e-ac89743fee30
-- title:
--   Two: exists sqrt
-- statement:
--   The Two construction uses the exists sqrt property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/TwoRoot.lean#L16-L29
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/ResidueCharacters/TwoRoot.lean#L16-L29

import Mathlib
import Definitions.hex_45.hex_fe.Def_Development_AbelianVarietyTheory_Proofs_InertiaEigenvalues_SplitPrimePlaceCmTypeConjugate
import Definitions.hex_35.hex_b2.Def_Development_AutomorphicArithmetic_ResidueCharacters_TwoRoot
import Theorems.hex_26.hex_60.Thm_GlobalTheory_SplitType_exists_sqrt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain Formalism Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.N Formalism.FrobeniusOrbits GlobalTheory.IndefiniteRowSideFullHecke.SplitPlaceTypes
open GlobalTheory.SplitRowProbe GlobalTheory.SplitType
open UpperTheory UpperTheory.N UpperTheory.N.Two

theorem UpperTheory.N.Two.exists_sqrt {l : ℕ} [Fact l.Prime] (h2 : l = 2) {d k : ℕ} (hk : d + 1 = 8 * k) :
    ∃ s : ℤ_[l], s ^ 2 = -(d : ℤ_[l]) := by sorry
