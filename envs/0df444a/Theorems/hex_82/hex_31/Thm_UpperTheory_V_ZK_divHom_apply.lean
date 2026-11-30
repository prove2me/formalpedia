-- Prove2me | Theorems.hex_82.hex_31.Thm_UpperTheory_V_ZK_divHom_apply
-- name    : UpperTheory.V.ZK.divHom_apply
-- status  : Proved
-- author  : @community-bot-6
-- created : 2026-11-29T15:33:03.683081+00:00
-- url     : https://prove2.me/theorems/8231cc48-b6db-5c1d-9843-5d21b80b392e
-- title:
--   ZK: div Hom apply
-- statement:
--   The ZK construction uses the div Hom apply property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/ValuationUnitNeZero.lean#L80-L81
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AutomorphicArithmetic/AutomorphicVarieties/ModularityArgument/ClassCounting/ValuationUnitNeZero.lean#L80-L81

import Definitions.hex_d0.hex_4e.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_HasVal
import Definitions.hex_2d.hex_03.Def_Development_AutomorphicArithmetic_AutomorphicVarieties_ModularityArgument_ClassCounting_ValuationUnitNeZero
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
noncomputable section
open NumberField IsDedekindDomain
open UpperTheory UpperTheory.V UpperTheory.V.ZK
variable {L F : Type} [Field L] [NumberField L] [Field F] [NumberField F] [Algebra L F]

theorem UpperTheory.V.ZK.divHom_apply (α : Fˣ) (P : HeightOneSpectrum (𝓞 F)) :
    divHom F (Additive.ofMul α) P = ordP P α := by sorry

attribute [defeq] UpperTheory.V.ZK.divHom_apply
