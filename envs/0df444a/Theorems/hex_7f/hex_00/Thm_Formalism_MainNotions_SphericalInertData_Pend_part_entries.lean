-- Prove2me | Theorems.hex_7f.hex_00.Thm_Formalism_MainNotions_SphericalInertData_Pend_part_entries
-- name    : Formalism.MainNotions.SphericalInertData.Pend.part_entries
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T17:31:17.559877+00:00
-- url     : https://prove2.me/theorems/7f00855c-671a-5b0e-b7f8-ed445702f702
-- title:
--   Pend: part entries
-- statement:
--   The Pend construction uses the part entries property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SphericalInertData.lean#L86-L107
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SphericalInertData.lean#L86-L107

import Definitions.hex_af.hex_78.Def_Formalism_LocalRingCardinality_RhoDetPrimeEqMuTildeMulChiPow
import Definitions.hex_12.hex_74.Def_Formalism_SharpRestriction_LevelLetterCocycles_SphericalInertData
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.SphericalInertData
open Formalism.BasicNotions Formalism.MainNotions.N NumberField IsDedekindDomain Formalism.ConjugateSelfDual Polynomial Filter
variable (D : D7)
variable {D}

theorem Formalism.MainNotions.SphericalInertData.Pend.part_entries (hP : Pend D) {j : ℕ} {π : D.nbc.AU j} {Pa : List (Part D.naut.CG)}
    (h : IsBC D.nd D.naut D.nbc j π Pa) (p : Part D.naut.CG) (hp : p ∈ Pa) (τ : D.host.E →+* ℂ) :
    (D.naut.infG p.π τ).Nodup ∧ ∀ x ∈ D.naut.infG p.π τ, ∃ k : ℤ,
      x = (k : ℂ) + ((D.R.nV : ℂ) - p.d) / 2 := by sorry
