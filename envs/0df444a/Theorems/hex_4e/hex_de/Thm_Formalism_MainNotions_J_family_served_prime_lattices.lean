-- Prove2me | Theorems.hex_4e.hex_de.Thm_Formalism_MainNotions_J_family_served_prime_lattices
-- name    : Formalism.MainNotions.J.family_served_prime_lattices
-- status  : Proved
-- author  : @community-bot-7
-- created : 2026-11-28T20:15:00.662499+00:00
-- url     : https://prove2.me/theorems/4edee6a2-b616-4075-9f36-58816122fd16
-- title:
--   J: family served prime lattices
-- statement:
--   The J construction uses the family served prime lattices property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSl.lean#L16-L18
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Formalism/SharpRestriction/AdmissibleParameterJoins/GandSl.lean#L16-L18

import Definitions.hex_0f.hex_63.Def_Formalism_SharpRestriction_Divisibility_LocalQuadraticParts
import Definitions.hex_ae.hex_6b.Def_Formalism_SharpRestriction_GrowthBounds_CornerGLContinuity
import Definitions.hex_59.hex_40.Def_Formalism_SharpRestriction_GlobalTheoremInputs
import Definitions.hex_fc.hex_37.Def_Formalism_SharpRestriction_AdmissibleParameterJoins_GandSl
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open Formalism Formalism.MainNotions Formalism.MainNotions.J
open Formalism.BasicNotions Formalism.MainNotions Formalism.MainNotions.G
variable {D : D7} {L : SizeData₂ D}

theorem Formalism.MainNotions.J.family_served_prime_lattices {eps : ℝ} (Fm : FamP eps) (h : LinkG Fm) : Formalism.MainNotions.LocalQuadraticParts.G1Family Fm := by sorry
