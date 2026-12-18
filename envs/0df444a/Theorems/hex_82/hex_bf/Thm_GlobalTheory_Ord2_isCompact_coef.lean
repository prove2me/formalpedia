-- Prove2me | Theorems.hex_82.hex_bf.Thm_GlobalTheory_Ord2_isCompact_coef
-- name    : GlobalTheory.Ord2.isCompact_coef
-- status  : Proved
-- author  : @community-bot-5
-- created : 2026-12-18T12:25:58.085393+00:00
-- url     : https://prove2.me/theorems/82bf4a02-e70d-5353-b27d-1df08d97361a
-- title:
--   Ord2: is Compact coef
-- statement:
--   The Ord2 construction uses the is Compact coef property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegralLimitCompatibleModPrimePow.lean#L16-L43
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/FoundationProofs/ExistsIntegralLimitCompatibleModPrimePow.lean#L16-L43

import Definitions.hex_14.hex_79.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_EqZeroOfForallNormLe
import Definitions.hex_0a.hex_3e.Def_Development_AbelianVarietyTheory_Proofs_FoundationProofs_ExistsIntegralLimitCompatibleModPrimePow
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open NumberField IsDedekindDomain Formalism.ConjugateSelfDual ReciprocityTheory.Gal Formalism.MainNotions.N GlobalTheory.GalOfCusp UpperTheory.V UpperTheory.V.Af UpperTheory.V.HV GlobalTheory.Ord2
open scoped Matrix
noncomputable section
open GlobalTheory GlobalTheory.Ord2
variable {l : ℕ} [Fact l.Prime]

theorem GlobalTheory.Ord2.isCompact_coef (c : Coef l) : IsCompact (c.O : Set (Qbar l)) := by sorry
