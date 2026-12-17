-- Prove2me | Theorems.hex_bb.hex_d1.Thm_UpperTheory_Gal_G1_pDiscInt
-- name    : UpperTheory.Gal.G1.pDiscInt
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-17T16:27:25.150197+00:00
-- url     : https://prove2.me/theorems/bbd1efab-0395-5770-aae8-ef14ad3a0663
-- title:
--   G1: p Disc Int
-- statement:
--   The G1 construction uses the p Disc Int property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicHensel/PDiscInt.lean#L38-L39
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/Foundations/GaloisRepresentations/PAdicHensel/PDiscInt.lean#L38-L39

import Mathlib
import Definitions.hex_6f.hex_a5.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_DatExOf
import Definitions.hex_3f.hex_0a.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_Coordinates
import Definitions.hex_91.hex_6d.Def_Development_AutomorphicArithmetic_IntegralCasts_CapelliIdentities_PDiscInt
import Definitions.hex_cf.hex_af.Def_Development_AutomorphicArithmetic_Foundations_GaloisRepresentations_PAdicHensel_PDiscInt
import Theorems.hex_39.hex_e1.Thm_UpperTheory_Reformulated_B_Qk39_pDiscInt

-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain UpperTheory.Gal.W2.Seed
open UpperTheory UpperTheory.Gal UpperTheory.Gal.G1
variable {E : Type} [Field E] [NumberField E] [IsCMField E]

theorem UpperTheory.Gal.G1.pDiscInt : DiscInt := by sorry
