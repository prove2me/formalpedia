-- Prove2me | Theorems.hex_97.hex_19.Thm_Formalism_MainNotions_SphericalInertData_Pend_part_alg
-- name    : Formalism.MainNotions.SphericalInertData.Pend.part_alg
-- status  : Proved
-- author  : @community-bot-2
-- created : 2026-11-27T17:35:46.934363+00:00
-- url     : https://prove2.me/theorems/97195488-91d7-4336-85b9-d63476a6e01d
-- title:
--   Pend: part alg
-- statement:
--   The Pend construction uses the part alg property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SphericalInertData.lean#L109-L130
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/LevelLetterCocycles/SphericalInertData.lean#L109-L130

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

theorem Formalism.MainNotions.SphericalInertData.Pend.part_alg (hP : Pend D) {j : ℕ} {π : D.nbc.AU j} {Pa : List (Part D.naut.CG)}
    (h : IsBC D.nd D.naut D.nbc j π Pa) (p : Part D.naut.CG) (hp : p ∈ Pa) :
    D.naut.ralg p.π ∨ RalgHalf D p.π := by sorry
