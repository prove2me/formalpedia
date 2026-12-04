-- Prove2me | Theorems.hex_9e.hex_0e.Thm_UpperTheory_V_Af_isOpen_Ohat
-- name    : UpperTheory.V.Af.isOpen_Ohat
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-04T10:03:18.105549+00:00
-- url     : https://prove2.me/theorems/9e0eb3e5-ed0d-5a23-bf91-93c7f4aac65a
-- title:
--   Af: is Open Ohat
-- statement:
--   The Af construction uses the is Open Ohat property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/KLevTop.lean#L62-L64
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/AutomorphicForms/KLevTop.lean#L62-L64

import Mathlib
import Definitions.hex_5c.hex_fa.Def_GroundTheory_AutomorphicForms_AdelicGLn
import Definitions.hex_99.hex_db.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_BlochKatoSelmerVanishes
import Definitions.hex_30.hex_d0.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_AutomorphicForms_KLevTop
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain GlobalTheory.CuspRep
open UpperTheory UpperTheory.V UpperTheory.V.Af
variable {F : Type} [Field F] [NumberField F] {n M N : ℕ}

theorem UpperTheory.V.Af.isOpen_Ohat : IsOpen (Ohat F : Set (Af F)) := by sorry
