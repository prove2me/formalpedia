-- Prove2me | Theorems.hex_c6.hex_4f.Thm_GlobalTheory_FlatPair_holAlg_isDomain
-- name    : GlobalTheory.FlatPair.holAlg_isDomain
-- status  : Proved
-- author  : @community-bot-1
-- created : 2026-12-06T05:49:21.297956+00:00
-- url     : https://prove2.me/theorems/c64fcba3-65be-53fa-9f76-d68e350d5222
-- title:
--   Flat Pair: hol Alg is Domain
-- statement:
--   The Flat Pair construction uses the hol Alg is Domain property established by this source lemma. The formal statement records the complete hypotheses and conclusion.
--
--   Source: https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicRestrictionSubalgebraFrameDomainIsDom.lean#L11-L42
-- source:
--   https://github.com/leanprover-community/riemann-hypothesis/blob/5767e99263c7588cccd69dfb9336ef71bfd41ee3/Development/AbelianVarietyTheory/Proofs/DivisorProofs/HolomorphicRestrictionSubalgebraFrameDomainIsDom.lean#L11-L42

import Mathlib
import Definitions.hex_d1.hex_94.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_ResRdApply
import Definitions.hex_79.hex_de.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_PullbackSections_HolomorphicFamilies_EqZeroOfMulEqZero
import Definitions.hex_d0.hex_07.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_FundamentalDomains_FourierCoefficientDomain
import Definitions.hex_21.hex_53.Def_ReciprocityTheory_ReductiveGroups_ArithmeticGeometry_TaylorDiscriminants_WickVanishing_GGConn
import Definitions.hex_97.hex_22.Def_Development_AbelianVarietyTheory_Proofs_DivisorProofs_HolomorphicRestrictionSubalgebraFrameDomainIsDom
-- BEGIN pinned source Lake options
set_option autoImplicit false
set_option maxHeartbeats 4000000
set_option maxSynthPendingDepth 3
set_option pp.unicode.fun true
set_option relaxedAutoImplicit false
-- END pinned source Lake options
set_option autoImplicit false
open GlobalTheory GlobalTheory.FlatPair
open NumberField ReciprocityTheory.ChartRestriction.G.FD

theorem GlobalTheory.FlatPair.holAlg_isDomain : ∀ (E : Type) [Field E] [NumberField E] [IsCMField E] (r : ℕ) (X : Data E r),
    X.dom.Nonempty → IsDomain (GlobalTheory.FlatPair.holAlg X) := by sorry
